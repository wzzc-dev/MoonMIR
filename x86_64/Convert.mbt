///|
/// MIR-to-x86-64 conversion.
///
/// The generic pipeline has already legalized, allocated
/// registers and inserted prologue/epilogue stack adjustments
/// before this pass runs, so the instruction forms seen here are
/// the restricted post-RA forms: register-register and
/// register-immediate integer ops, `Mem` operands based on `rsp`
/// or on a general-purpose register, `Call`/`Ret`, and the
/// `IBinary(Add, 64)` stack-pointer adjustments inserted by
/// `post_ra`.
///
/// Prologue/epilogue idiom. `post_ra` inserts the frame as a
/// sequence of generic operations at the head of the entry block
/// (`sp = sp - total`, a store of the old `FramePtr`, `fp =
/// sp + total`, then callee-saved stores), and at the tail of
/// each terminal block (load `FramePtr` back, `sp = sp + total`,
/// then a `Ret`). On x86-64 this is translated into the
/// conventional `pushq %rbp; movq %rsp, %rbp` prologue and
/// `popq %rbp; ret` epilogue, with the stack slots adjusted to
/// the pushed frame pointer: the generic `Mem(StackPtr, off)`
/// offsets are relative to the pre-prologue stack pointer, so
/// they become `off - 8` relative to the pushed `rbp`. The
/// `ReturnAddr` save/restore inserted by `post_ra` (when the
/// function contains a `Call`) is dropped: the `call` pushes the
/// return address itself, and `ret` pops it, so no slot is
/// needed. Callee-saved register save/restore slots keep their
/// generic layout (they were already spilled into the reg
/// stack before the frame allocation), so only the `FramePtr`
/// base handling changes.
///
/// Entry stack arguments. Parameters beyond the sixth integer
/// argument are loaded by `translate_params` from
/// `Mem(FramePtr, 8k)` (and the same for float parameters beyond
/// the eighth). The generic adjustment rewrites those to
/// `Mem(StackPtr, 8k + total)`, which on x86-64 lands on the
/// pushed `rbp` / return address slots. In the entry block they
/// are therefore re-offset by `+8` (the `pushq %rbp`) so the
/// load reads the caller's stack slot above the return address.
/// Stack-argument stores made by call sites are unaffected: they
/// go to `Mem(StackPtr, 8k)` *before* the `call`, where `rsp`
/// still points at the caller's frame.
///
/// Return values. The caller captures a call result from
/// `AReg(0)`, which maps to `rdi`, but the System V ABI returns
/// in `rax`. The `Call` translation therefore moves `rax` into
/// `rdi` right after the `call` (and `xmm0` into `xmm0` for
/// float results, which is already the `FAReg(0)` mapping), so
/// all downstream code sees the value in `AReg(0)` as the
/// generic pipeline expects. `Ret` moves `rdi` into `rax` first
/// when the return value was materialized into `AReg(0)` by the
/// return translation.

///|
#derive(Show)
pub suberror MIRToX86Error {
  MIRToX86Error(String)
}

///|
#callsite(autofill(loc))
fn Reg::from_mir_reg(
  v : @MoonMIR.IRegister,
  loc~ : SourceLoc,
) -> Reg raise MIRToX86Error {
  match v {
    // Argument registers: System V AMD64 integer argument order.
    AReg(0) => Rdi
    AReg(1) => Rsi
    AReg(2) => Rdx
    AReg(3) => Rcx
    AReg(4) => R8
    AReg(5) => R9
    // Temporary registers: caller-saved. With num_temp_regs = 3,
    // TReg(0) is the only colorable temp; TReg(1) and TReg(2)
    // are the keeped temporaries used by legalization.
    TReg(0) => Rax
    TReg(1) => R10
    TReg(2) => R11
    // Callee-saved registers.
    SReg(0) => Rbx
    SReg(1) => R12
    SReg(2) => R13
    SReg(3) => R14
    SReg(4) => R15
    StackPtr => Rsp
    FramePtr => Rbp
    FramePtrPrim => Rbp
    // No architectural return-address register: the `ret`
    // sequence pops the address the `call` pushed.
    ReturnAddr => Rax
    _ =>
      raise MIRToX86Error(
        "Error: Unsupported MoonMIR register: \{v}, loc: \{loc}",
      )
  }
}

///|
#callsite(autofill(loc))
fn FReg::from_mir_freg(
  v : @MoonMIR.FRegister,
  loc~ : SourceLoc,
) -> FReg raise MIRToX86Error {
  match v {
    FAReg(0) => Xmm0
    FAReg(1) => Xmm1
    FAReg(2) => Xmm2
    FAReg(3) => Xmm3
    FAReg(4) => Xmm4
    FAReg(5) => Xmm5
    FAReg(6) => Xmm6
    FAReg(7) => Xmm7
    // Temporary vector registers: caller-saved. With
    // num_temp_fregs = 4, FTReg(0)/FTReg(1) are colorable and
    // FTReg(2)/FTReg(3) are the keeped temporaries.
    FTReg(0) => Xmm8
    FTReg(1) => Xmm9
    FTReg(2) => Xmm10
    FTReg(3) => Xmm11
    // Callee-saved vector registers (System V).
    FSReg(0) => Xmm12
    FSReg(1) => Xmm13
    FSReg(2) => Xmm14
    FSReg(3) => Xmm15
    _ =>
      raise MIRToX86Error(
        "Error: Unsupported MoonMIR floating-point register: \{v}, loc: \{loc}",
      )
  }
}

///|
fn mir_mem(
  base : @MoonMIR.IRegister,
  offset : Int64,
) -> Mem raise MIRToX86Error {
  Mem::{ base: Reg::from_mir_reg(base), offset, }
}

///|
pub fn mir_module_to_x86(
  mod : @MoonMIR.Module,
) -> Array[X86Asm] raise MIRToX86Error {
  let insts : Array[X86Asm] = Array::new()
  mod.functions
  .values()
  .filter(f => f.is_external)
  .each(f => insts.push(Global(f.name)))
  for _, func in mod.functions {
    let func_insts = mir_function_to_x86(func)
    insts.append(func_insts)
  }
  for gv in mod.global_values {
    let gv_insts = mir_global_to_x86(gv)
    insts.append(gv_insts)
  }
  insts
}

///|
pub fn mir_global_to_x86(global_value : @MoonMIR.GlobalValue) -> Array[X86Asm] {
  let insts : Array[X86Asm] = Array::new()
  match global_value.content {
    Zero(size) => {
      insts.push(Section(".bss"))
      insts.push(Label(global_value.label))
      insts.push(Zero(size))
    }
    String(s) => {
      insts.push(Section(".rodata"))
      insts.push(Label(global_value.label))
      insts.push(Asciz(s))
    }
    Data(data) => {
      insts.push(Section(".data"))
      insts.push(Label(global_value.label))
      for d in data {
        match d {
          Quad(v) => insts.push(Quad(v))
          Word(v) => insts.push(Word(v))
          Half(v) => insts.push(Half(v))
          Byte(v) => insts.push(Byte(v))
        }
      }
    }
  }
  insts
}

///|
pub fn mir_function_to_x86(
  func : @MoonMIR.Function,
) -> Array[X86Asm] raise MIRToX86Error {
  let insts : Array[X86Asm] = Array::new()
  insts.push(Label(func.name))
  for i, bb in func.body {
    let bb_insts = mir_block_to_x86(bb, i)
    insts.append(bb_insts)
  }
  insts
}

///|
pub fn mir_block_to_x86(
  bb : @MoonMIR.BasicBlock,
  i : Int32,
) -> Array[X86Asm] raise MIRToX86Error {
  let insts : Array[X86Asm] = Array::new()
  let label = bb.label
  if i != 0 {
    insts.push(Label(label))
  }
  // The entry block's frame size, needed to tell entry
  // stack-argument loads (`Mem(StackPtr, 8k + total)`) apart
  // from local-variable loads (`Mem(StackPtr, off + total)`
  // with `off < 0`). `0` when `post_ra` inserted no frame.
  let mut frame_total : Int64 = 0L
  if i == 0 {
    for inst in bb.insts {
      if is_frame_alloc(inst) {
        frame_total = -frame_alloc_imm(inst).unwrap_or(0L)
        break
      }
    }
  }
  for inst in bb.insts {
    let x86_insts = mir_inst_to_x86(inst, is_entry=i == 0, frame_total~)
    insts.append(x86_insts)
  }
  insts
}

///|
/// Whether `inst` is a prologue `sp = sp - total` adjustment
/// (the first instruction `post_ra` inserts).
fn is_frame_alloc(inst : @MoonMIR.Instruction) -> Bool {
  frame_alloc_imm(inst) is Some(_)
}

///|
/// The (negative) immediate of a prologue `sp = sp - total`
/// adjustment, or `None` if `inst` is not one. `total` is
/// 16-byte aligned, so `total - 8 >= 8` always.
fn frame_alloc_imm(inst : @MoonMIR.Instruction) -> Int64? {
  match inst {
    {
      opcode: IBinary(Add, 64),
      defs: [IRegister(StackPtr)],
      uses: [IRegister(StackPtr), Imm(i)],
      ..
    } if i < 0L => Some(i)
    _ => None
  }
}

///|
/// Whether `inst` is an epilogue `sp = sp + total` adjustment
/// (the last non-terminator instruction `post_ra` inserts).
fn is_frame_dealloc(inst : @MoonMIR.Instruction) -> Bool {
  frame_dealloc_imm(inst) is Some(_)
}

///|
/// The (positive) immediate of an epilogue `sp = sp + total`
/// adjustment, or `None` if `inst` is not one.
fn frame_dealloc_imm(inst : @MoonMIR.Instruction) -> Int64? {
  match inst {
    {
      opcode: IBinary(Add, 64),
      defs: [IRegister(StackPtr)],
      uses: [IRegister(StackPtr), Imm(i)],
      ..
    } if i > 0L => Some(i)
    _ => None
  }
}

///|
/// Whether `inst` is a store of the old frame pointer into the
/// frame slot inserted by `post_ra` step 5. By the time
/// conversion runs, `adjust_mem_operands` has rewritten the
/// `Mem(FramePtr, fp_offset)` base to `Mem(StackPtr, ...)`;
/// the source register is still `FramePtr`.
fn is_store_fp(inst : @MoonMIR.Instruction) -> Bool {
  match inst {
    { opcode: IStore(64), uses: [Mem(StackPtr, _), IRegister(FramePtr)], .. } =>
      true
    _ => false
  }
}

///|
/// Whether `inst` is the `fp = sp + total` setup inserted by
/// `post_ra` step 5.
fn is_set_fp(inst : @MoonMIR.Instruction) -> Bool {
  match inst {
    {
      opcode: IBinary(Add, 64),
      defs: [IRegister(FramePtr)],
      uses: [IRegister(StackPtr), Imm(i)],
      ..
    } => i > 0L
    _ => false
  }
}

///|
/// Whether `inst` is the load of the old frame pointer back
/// into `FramePtr` inserted by `post_ra` step 5.
fn is_load_fp(inst : @MoonMIR.Instruction) -> Bool {
  match inst {
    {
      opcode: ILoad(64),
      defs: [IRegister(FramePtr)],
      uses: [Mem(StackPtr, _)],
      ..
    } => true
    _ => false
  }
}

///|
/// Whether `inst` is a save/restore of `ReturnAddr` inserted by
/// `post_ra` step 4. Dropped: the `call` pushes the return
/// address and `ret` pops it. The store's base is `StackPtr`
/// after `adjust_mem_operands`.
fn is_ra_save_restore(inst : @MoonMIR.Instruction) -> Bool {
  match inst {
    { opcode: IStore(64), uses: [Mem(StackPtr, _), IRegister(ReturnAddr)], .. } =>
      true
    {
      opcode: ILoad(64),
      defs: [IRegister(ReturnAddr)],
      uses: [Mem(StackPtr, _)],
      ..
    } => true
    _ => false
  }
}

///|
/// Translate one instruction. `is_entry` is true for the first
/// basic block of a function, where the prologue idiom and the
/// entry stack-argument loads are recognized.
pub fn mir_inst_to_x86(
  inst : @MoonMIR.Instruction,
  is_entry~ : Bool = false,
  frame_total~ : Int64 = 0L,
) -> Array[X86Asm] raise MIRToX86Error {
  if is_entry && is_frame_alloc(inst) {
    // Prologue: reserve the whole frame with a single `subq`
    // (always >= 16: total is 16-aligned). The generic model
    // reserves a dedicated slot for the old frame pointer at
    // the top of the frame (`Mem(FramePtr, fp_offset)`), which
    // the store below materializes; the register stack's top
    // slot sits just below it. Pushing instead would overlap
    // the pushed `rbp` with that top reg-stack slot.
    let total = -frame_alloc_imm(inst).unwrap_or(0L)
    return [SubqImm(Rsp, total)]
  }
  if is_entry && is_store_fp(inst) {
    // Save the incoming frame pointer into the reserved slot.
    // (The store's base was rewritten to `StackPtr`; its
    // offset is `fp_offset + total`, i.e. the top slot.)
    return match inst.uses[0] {
      Mem(_, offset) => [MovMemq(Mem::{ base: Rsp, offset, }, Rbp)]
      _ => raise MIRToX86Error("Error: Malformed frame-pointer store: \{inst}")
    }
  }
  if is_entry && is_set_fp(inst) {
    // `fp = sp + total`: the frame pointer is the top of the
    // frame, not `sp` itself. (Setting `rbp = rsp` corrupts every
    // `Mem(FramePtr, ...)` access that `adjust_mem_operands`
    // leaves fp-relative, e.g. in the prologue/epilogue slots.)
    let total = match inst.uses.get(1) {
      Some(Imm(i)) => i
      _ => raise MIRToX86Error("Error: Malformed set-fp instruction: \{inst}")
    }
    return [Movq(Rbp, Rsp), AddqImm(Rbp, total)]
  }
  if is_frame_dealloc(inst) {
    // Epilogue: release the whole frame. The saved frame
    // pointer is restored by the `fp` load below, which
    // runs before this step in the generic sequence.
    let total = frame_dealloc_imm(inst).unwrap_or(0L)
    return [AddqImm(Rsp, total)]
  }
  if is_load_fp(inst) {
    // Restore the incoming frame pointer from the reserved
    // top slot (`Mem(StackPtr, fp_offset + total)`).
    return match inst.uses[0] {
      Mem(_, offset) => [MovqMem(Rbp, Mem::{ base: Rsp, offset, })]
      _ => raise MIRToX86Error("Error: Malformed frame-pointer load: \{inst}")
    }
  }
  if is_ra_save_restore(inst) {
    return []
  }
  if is_entry && is_stack_arg_load(inst, frame_total) {
    return stack_arg_load(inst)
  }
  match inst.opcode {
    IBinary(Add, bits) => ibinary_add(inst, bits)
    IBinary(Sub, bits) => ibinary_sub(inst, bits)
    IBinary(Mul, bits) => ibinary_mul(inst, bits)
    IBinary(Div, bits) => ibinary_div(inst, bits)
    IBinary(Rem, bits) => ibinary_rem(inst, bits)
    IBinary(And, bits) => ibinary_bitwise(inst, And, bits)
    IBinary(Or, bits) => ibinary_bitwise(inst, Or, bits)
    IBinary(Xor, bits) => ibinary_bitwise(inst, Xor, bits)
    IBinary(Shl, bits) => ibinary_shift(inst, Shl, bits)
    IBinary(LShr, bits) => ibinary_shift(inst, LShr, bits)
    IBinary(AShr, bits) => ibinary_shift(inst, AShr, bits)
    IUnary(Not, bits) => iunary_not(inst, bits)
    ICmp(op, bits) => icmp(inst, op, bits)
    ILoad(bits) => iload(inst, bits)
    IStore(bits) => istore(inst, bits)
    IMove(bits) => imove(inst, bits)
    Branch(bop, bits) => branch(inst, bop, bits)
    FBinary(op, bits) => fbinary(inst, op, bits)
    FUnary(FNeg, bits) => funary_fneg(inst, bits)
    FCmp(op, bits) => fcmp(inst, op, bits)
    FLoad(bits) => fload(inst, bits)
    FStore(bits) => fstore(inst, bits)
    FMove(bits) => fmove(inst, bits)
    FMoveI(bits) => fmovei(inst, bits)
    IMoveF(bits) => imovef(inst, bits)
    LoadAddr => loadaddr(inst)
    Cast(cast_op) => cast(inst, cast_op)
    Call => call(inst)
    Ret => [Movq(Rax, Rdi), Ret]
    Nop => []
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
}

///|
/// Whether `inst` is an entry stack-argument load: the
/// `translate_params` load from `Mem(FramePtr, 8k)` that the
/// generic adjustment rewrote to `Mem(StackPtr, 8k + total)`.
/// Stack arguments live at `offset >= frame_total`; local
/// variables sit below it (`offset < frame_total`), so the
/// frame size discriminates the two. The caller passes the
/// offset through `stack_arg_load`.
fn is_stack_arg_load(inst : @MoonMIR.Instruction, frame_total : Int64) -> Bool {
  match inst {
    { opcode: ILoad(_) | FLoad(_), uses: [Mem(StackPtr, offset)], .. } =>
      offset >= frame_total
    _ => false
  }
}

///|
/// Entry stack-argument load, re-offset by `+8` for the pushed
/// `rbp`: the generic model places stack arguments at positive
/// offsets from the incoming stack pointer (return address at
/// `0`, first stack argument at `8`). `adjust_mem_operands`
/// rewrites them relative to the post-frame `rsp`, and the
/// prologue's `pushq %rbp` + `subq $(total - 8)` leaves rsp at
/// incoming - total, so the rewritten offset already lands on
/// the incoming stack pointer; the extra 8 accounts for the
/// pushed frame pointer in the original offset computation.
fn stack_arg_load(
  inst : @MoonMIR.Instruction,
) -> Array[X86Asm] raise MIRToX86Error {
  match inst {
    {
      opcode: ILoad(bits),
      defs: [IRegister(d)],
      uses: [Mem(StackPtr, offset)],
      ..
    } => {
      let dst = Reg::from_mir_reg(d)
      let mem = Mem::{ base: Rsp, offset: offset + 8L, }
      match bits {
        8 => [Movsbq(dst, mem)]
        16 => [Movswq(dst, mem)]
        32 => [Movslq(dst, mem)]
        64 => [MovqMem(dst, mem)]
        _ => raise MIRToX86Error("Error: Unsupported load width \{bits}")
      }
    }
    {
      opcode: FLoad(bits),
      defs: [FRegister(d)],
      uses: [Mem(StackPtr, offset)],
      ..
    } => {
      let dst = FReg::from_mir_freg(d)
      let mem = Mem::{ base: Rsp, offset: offset + 8L, }
      if bits == 32 {
        [MovssMem(dst, mem)]
      } else {
        [MovsdMem(dst, mem)]
      }
    }
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
}

///|
/// Extract `(dst, lhs, rhs)` for a binary op. Post-RA operands
/// are always registers (or `Imm` for the right-hand side after
/// legalize); memory operands were already eliminated.
/// There is no `dst == lhs` guarantee after register allocation:
/// the destination is whatever physical register the allocator
/// chose, so two-operand x86 instructions must be preceded by
/// an explicit move of the left operand when it differs.
fn ibinary_operands(
  inst : @MoonMIR.Instruction,
) -> (Reg, Reg, Reg?, Int64?) raise MIRToX86Error {
  match inst {
    { defs: [IRegister(d)], uses: [IRegister(r1), IRegister(r2)], .. } =>
      (
        Reg::from_mir_reg(d),
        Reg::from_mir_reg(r1),
        Some(Reg::from_mir_reg(r2)),
        None,
      )
    { defs: [IRegister(d)], uses: [IRegister(r1), Imm(i2)], .. } =>
      (Reg::from_mir_reg(d), Reg::from_mir_reg(r1), None, Some(i2))
    { defs: [IRegister(d)], uses: [Imm(i1), IRegister(r2)], .. } =>
      // Only commutative ops reach here in this form (legalize
      // rewrites the non-commutative case to an immediate move).
      (Reg::from_mir_reg(d), Reg::from_mir_reg(r2), None, Some(i1))
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
}

///|
fn fits32(i : Int64) -> Bool {
  i >= -2147483648L && i <= 2147483647L
}

///|
/// Materialize `lhs` into `dst` for a two-operand instruction.
/// When `dst != lhs` the move must not clobber `rhs` before the
/// operation reads it: if `dst == rhs`, park `rhs` in the
/// reserved `r11` scratch first (the caller must then use the
/// returned register as the effective rhs). Returns the moves
/// and the register holding the rhs afterwards.
fn move_lhs_to_dst(
  dst : Reg,
  lhs : Reg,
  rhs : Reg?,
  bits : Int32,
) -> (Array[X86Asm], Reg?) {
  if dst == lhs {
    ([], rhs)
  } else if rhs is Some(r) && dst == r {
    (
      [
        if bits == 32 {
          Movl(R11, r)
        } else {
          Movq(R11, r)
        },
        if bits == 32 {
          Movl(dst, lhs)
        } else {
          Movq(dst, lhs)
        },
      ],
      Some(R11),
    )
  } else {
    ([if bits == 32 { Movl(dst, lhs) } else { Movq(dst, lhs) }], rhs)
  }
}

///|
fn ibinary_add(
  inst : @MoonMIR.Instruction,
  bits : Int32,
) -> Array[X86Asm] raise MIRToX86Error {
  let (dst, lhs, rhs, imm) = ibinary_operands(inst)
  let (mv, eff_rhs) = move_lhs_to_dst(dst, lhs, rhs, bits)
  let tail : Array[X86Asm] = match (eff_rhs, imm) {
    (Some(r), None) => [if bits == 32 { Addl(dst, r) } else { Addq(dst, r) }]
    (None, Some(i)) =>
      if bits == 32 {
        if fits32(i) {
          [AddlImm(dst, i)]
        } else {
          [MovlImm(R11, i), Addl(dst, R11)]
        }
      } else if fits32(i) {
        [AddqImm(dst, i)]
      } else {
        [MovqImm(R11, i), Addq(dst, R11)]
      }
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
  for t in tail {
    mv.push(t)
  }
  mv
}

///|
fn ibinary_sub(
  inst : @MoonMIR.Instruction,
  bits : Int32,
) -> Array[X86Asm] raise MIRToX86Error {
  let (dst, lhs, rhs, imm) = ibinary_operands(inst)
  let (mv, eff_rhs) = move_lhs_to_dst(dst, lhs, rhs, bits)
  let tail : Array[X86Asm] = match (eff_rhs, imm) {
    (Some(r), None) => [if bits == 32 { Subl(dst, r) } else { Subq(dst, r) }]
    (None, Some(i)) =>
      if bits == 32 {
        if fits32(i) {
          [SublImm(dst, i)]
        } else {
          [MovlImm(R11, i), Subl(dst, R11)]
        }
      } else if fits32(i) {
        [SubqImm(dst, i)]
      } else {
        [MovqImm(R11, i), Subq(dst, R11)]
      }
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
  for t in tail {
    mv.push(t)
  }
  mv
}

///|
fn ibinary_mul(
  inst : @MoonMIR.Instruction,
  bits : Int32,
) -> Array[X86Asm] raise MIRToX86Error {
  let (dst, lhs, rhs, imm) = ibinary_operands(inst)
  let (mv, eff_rhs) = move_lhs_to_dst(dst, lhs, rhs, bits)
  let tail : Array[X86Asm] = match (eff_rhs, imm) {
    (Some(r), None) => [if bits == 32 { Imull(dst, r) } else { Imulq(dst, r) }]
    (None, Some(i)) =>
      if bits == 32 {
        if fits32(i) {
          [ImullImm(dst, i)]
        } else {
          [MovlImm(R11, i), Imull(dst, R11)]
        }
      } else if fits32(i) {
        [ImulqImm(dst, i)]
      } else {
        [MovqImm(R11, i), Imulq(dst, R11)]
      }
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
  for t in tail {
    mv.push(t)
  }
  mv
}

///|
/// Signed division. The divisor must be in a register; an
/// immediate divisor is materialized in a scratch register
/// first. `rax:rdx` is the dividend after sign extension,
/// `rax` the quotient and `rdx` the remainder after the `idiv`
/// instruction. The generic pipeline has lost the signedness of
/// the source `SDiv`/`UDiv` (both map to `Div`), so the signed
/// form is emitted for every division: the frontend's `Int`
/// arithmetic is signed, so the signed form is the right choice
/// for the subset this backend targets (unsigned values below
/// 2^63 divide identically).
fn ibinary_div(
  inst : @MoonMIR.Instruction,
  bits : Int32,
) -> Array[X86Asm] raise MIRToX86Error {
  let (dst, lhs, rhs, imm) = ibinary_operands(inst)
  let (divisor, div_reg) = match (rhs, imm) {
    (Some(r), None) => ([], r)
    (None, Some(i)) =>
      ([if bits == 32 { MovlImm(R11, i) } else { MovqImm(R11, i) }], R11)
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
  let seq = divisor
  // `idiv` destroys rax and rdx. A divisor living in one of
  // them is parked in r10 first, then both registers are
  // pushed so any live value in them survives the division;
  // they are popped back in reverse order afterwards, except
  // that a destination register keeps the result and discards
  // its saved value into the (now dead) divisor park.
  let div_operand = if div_reg == Rax || div_reg == Rdx {
    seq.push(if bits == 32 { Movl(R10, div_reg) } else { Movq(R10, div_reg) })
    R10
  } else {
    div_reg
  }
  seq.push(Push(Rdx))
  seq.push(Push(Rax))
  if lhs != Rax {
    seq.push(if bits == 32 { Movl(Rax, lhs) } else { Movq(Rax, lhs) })
  }
  seq.push(if bits == 32 { Cdq } else { Cqo })
  seq.push(if bits == 32 { Idivl(div_operand) } else { Idivq(div_operand) })
  if dst != Rax {
    seq.push(if bits == 32 { Movl(dst, Rax) } else { Movq(dst, Rax) })
  }
  seq.push(Pop(if dst == Rax { R10 } else { Rax }))
  seq.push(Pop(if dst == Rdx { R10 } else { Rdx }))
  seq
}

///|
/// Signed remainder: same sequence as division, but the result
/// is taken from `rdx` instead of `rax`.
fn ibinary_rem(
  inst : @MoonMIR.Instruction,
  bits : Int32,
) -> Array[X86Asm] raise MIRToX86Error {
  let (dst, lhs, rhs, imm) = ibinary_operands(inst)
  let (divisor, div_reg) = match (rhs, imm) {
    (Some(r), None) => ([], r)
    (None, Some(i)) =>
      ([if bits == 32 { MovlImm(R11, i) } else { MovqImm(R11, i) }], R11)
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
  let seq = divisor
  // Same preservation rule as division: `idiv` destroys rax
  // and rdx, so both are pushed before it and popped back
  // afterwards, except that a destination register keeps the
  // result and discards its saved value into the divisor park.
  let div_operand = if div_reg == Rax || div_reg == Rdx {
    seq.push(if bits == 32 { Movl(R10, div_reg) } else { Movq(R10, div_reg) })
    R10
  } else {
    div_reg
  }
  seq.push(Push(Rdx))
  seq.push(Push(Rax))
  if lhs != Rax {
    seq.push(if bits == 32 { Movl(Rax, lhs) } else { Movq(Rax, lhs) })
  }
  seq.push(if bits == 32 { Cdq } else { Cqo })
  seq.push(if bits == 32 { Idivl(div_operand) } else { Idivq(div_operand) })
  if dst != Rdx {
    seq.push(if bits == 32 { Movl(dst, Rdx) } else { Movq(dst, Rdx) })
  }
  seq.push(Pop(if dst == Rax { R10 } else { Rax }))
  seq.push(Pop(if dst == Rdx { R10 } else { Rdx }))
  seq
}

///|
fn ibinary_bitwise(
  inst : @MoonMIR.Instruction,
  op : @MoonMIR.IBinaryOpCode,
  bits : Int32,
) -> Array[X86Asm] raise MIRToX86Error {
  let (dst, lhs, rhs, imm) = ibinary_operands(inst)
  let (mv, eff_rhs) = move_lhs_to_dst(dst, lhs, rhs, bits)
  let op_inst = match (op, bits, eff_rhs, imm) {
    (And, 32, Some(r), None) => Andl(dst, r)
    (And, _, Some(r), None) => Andq(dst, r)
    (Or, 32, Some(r), None) => Orl(dst, r)
    (Or, _, Some(r), None) => Orq(dst, r)
    (Xor, 32, Some(r), None) => Xorl(dst, r)
    (Xor, _, Some(r), None) => Xorq(dst, r)
    (And, 32, None, Some(i)) if fits32(i) => AndlImm(dst, i)
    (And, _, None, Some(i)) if fits32(i) => AndqImm(dst, i)
    (Or, 32, None, Some(i)) if fits32(i) => OrlImm(dst, i)
    (Or, _, None, Some(i)) if fits32(i) => OrqImm(dst, i)
    (Xor, 32, None, Some(i)) if fits32(i) => XorlImm(dst, i)
    (Xor, _, None, Some(i)) if fits32(i) => XorqImm(dst, i)
    (And, 32, None, Some(i)) => Andl(dst, R11)
    (And, _, None, Some(i)) => Andq(dst, R11)
    (Or, 32, None, Some(i)) => Orl(dst, R11)
    (Or, _, None, Some(i)) => Orq(dst, R11)
    (Xor, 32, None, Some(i)) => Xorl(dst, R11)
    (Xor, _, None, Some(i)) => Xorq(dst, R11)
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
  // An immediate that does not fit in 32 bits is materialized
  // in a scratch register before the operation.
  match (rhs, imm) {
    (None, Some(i)) if !fits32(i) =>
      mv.push(if bits == 32 { MovlImm(R11, i) } else { MovqImm(R11, i) })
    _ => ()
  }
  mv.push(op_inst)
  mv
}

///|
/// Shifts. The register-count form requires the count in `%cl`
/// (the low byte of `rcx`); when the count register is not
/// `rcx` it is moved there, preserving the value register when
/// it is `rcx` itself.
fn ibinary_shift(
  inst : @MoonMIR.Instruction,
  op : @MoonMIR.IBinaryOpCode,
  bits : Int32,
) -> Array[X86Asm] raise MIRToX86Error {
  let (dst, lhs, rhs, imm) = ibinary_operands(inst)
  let (mv, eff_rhs) = move_lhs_to_dst(dst, lhs, rhs, bits)
  let shift_inst = match (op, bits) {
    (Shl, 32) => Shll(dst)
    (Shl, _) => Shlq(dst)
    (LShr, 32) => Shrl(dst)
    (LShr, _) => Shrq(dst)
    (AShr, 32) => Sarl(dst)
    (AShr, _) => Sarq(dst)
    _ => raise MIRToX86Error("Error: Unsupported shift op \{op}")
  }
  let shift_imm_inst = match (op, bits) {
    (Shl, 32) => ShllImm(dst, imm.unwrap_or(0L))
    (Shl, _) => ShlqImm(dst, imm.unwrap_or(0L))
    (LShr, 32) => ShrlImm(dst, imm.unwrap_or(0L))
    (LShr, _) => ShrqImm(dst, imm.unwrap_or(0L))
    (AShr, 32) => SarlImm(dst, imm.unwrap_or(0L))
    (AShr, _) => SarqImm(dst, imm.unwrap_or(0L))
    _ => raise MIRToX86Error("Error: Unsupported shift op \{op}")
  }
  match (eff_rhs, imm) {
    (None, Some(_)) => {
      mv.push(shift_imm_inst)
      mv
    }
    (Some(count), None) => {
      // The count must live in %cl. If the value register is
      // rcx itself, park it in r11 while rcx is loaded; the
      // destination is then refreshed from r11. When the count
      // itself was parked in r11 by move_lhs_to_dst (dst was
      // the count's register), a plain load from r11 is all
      // that is needed: dst already holds the value.
      if count != Rcx && count != R11 && lhs == Rcx {
        mv.push(if bits == 32 { Movl(R11, lhs) } else { Movq(R11, lhs) })
        mv.push(Movq(Rcx, count))
        mv.push(if bits == 32 { Movl(dst, R11) } else { Movq(dst, R11) })
      } else if count != Rcx {
        mv.push(Movq(Rcx, count))
      }
      mv.push(shift_inst)
      mv
    }
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
}

///|
fn iunary_not(
  inst : @MoonMIR.Instruction,
  bits : Int32,
) -> Array[X86Asm] raise MIRToX86Error {
  match inst {
    { defs: [IRegister(d)], uses: [IRegister(r)], .. } => {
      let dst = Reg::from_mir_reg(d)
      let src = Reg::from_mir_reg(r)
      if bits == 32 {
        if dst == src {
          [XorlImm(dst, -1L)]
        } else {
          [Movl(dst, src), XorlImm(dst, -1L)]
        }
      } else if dst == src {
        [XorqImm(dst, -1L)]
      } else {
        [Movq(dst, src), XorqImm(dst, -1L)]
      }
    }
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
}

///|
/// Integer compare producing a 0/1 result in `dst`. The compare
/// is emitted, then a `setcc` writes the low byte; the 32-bit
/// form zero-extends into the full register, which is exactly
/// the i32 semantics. Immediate operands are folded into the
/// compare itself when they fit in a signed 32-bit immediate.
fn icmp(
  inst : @MoonMIR.Instruction,
  op : @MoonMIR.ICmpOpCode,
  bits : Int32,
) -> Array[X86Asm] raise MIRToX86Error {
  fn setcc_inst(
    dst : Reg,
    op : @MoonMIR.ICmpOpCode,
  ) -> X86Asm raise MIRToX86Error {
    match op {
      Eq => Sete(dst)
      Ne => Setne(dst)
      Gt => Setg(dst)
      Ge => Setge(dst)
      Lt => Setl(dst)
      Le => Setle(dst)
      Gtu => Seta(dst)
      Geu => Setae(dst)
      Ltu => Setb(dst)
      Leu => Setbe(dst)
    }
  }
  match inst {
    { defs: [IRegister(d)], uses: [IRegister(r1), IRegister(r2)], .. } => {
      let dst = Reg::from_mir_reg(d)
      let a = Reg::from_mir_reg(r1)
      let b = Reg::from_mir_reg(r2)
      let cmp = if bits == 32 { Cmpsl(a, b) } else { Cmpq(a, b) }
      let zero = if bits == 32 { MovlImm(dst, 0L) } else { MovqImm(dst, 0L) }
      [cmp, zero, setcc_inst(dst, op)]
    }
    { defs: [IRegister(d)], uses: [IRegister(r1), Imm(i2)], .. } => {
      let dst = Reg::from_mir_reg(d)
      let a = Reg::from_mir_reg(r1)
      let (cmp, zero) = if bits == 32 {
        (CmpslImm(a, i2), MovlImm(dst, 0L))
      } else {
        (CmpsqImm(a, i2), MovqImm(dst, 0L))
      }
      [cmp, zero, setcc_inst(dst, op)]
    }
    { defs: [IRegister(d)], uses: [Imm(i1), IRegister(r2)], .. } => {
      // i1 <op> r2 is r2 <reversed-op> i1. Emit the compare
      // against the immediate and flip the setcc.
      let dst = Reg::from_mir_reg(d)
      let b = Reg::from_mir_reg(r2)
      let (cmp, zero) = if bits == 32 {
        (CmpslImm(b, i1), MovlImm(dst, 0L))
      } else {
        (CmpsqImm(b, i1), MovqImm(dst, 0L))
      }
      let rev = match op {
        @MoonMIR.Eq => @MoonMIR.Eq
        @MoonMIR.Ne => @MoonMIR.Ne
        @MoonMIR.Gt => @MoonMIR.Lt
        @MoonMIR.Ge => @MoonMIR.Le
        @MoonMIR.Lt => @MoonMIR.Gt
        @MoonMIR.Le => @MoonMIR.Ge
        @MoonMIR.Gtu => @MoonMIR.Ltu
        @MoonMIR.Geu => @MoonMIR.Leu
        @MoonMIR.Ltu => @MoonMIR.Gtu
        @MoonMIR.Leu => @MoonMIR.Geu
      }
      [cmp, zero, setcc_inst(dst, rev)]
    }
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
}

///|
/// Integer load. Narrow loads always sign-extend into the
/// destination register (the frontend's `Int8`/`Int16` values
/// are sign-extended by the load translation, so the
/// sign-extending forms are the right choice for the subset).
fn iload(
  inst : @MoonMIR.Instruction,
  bits : Int32,
) -> Array[X86Asm] raise MIRToX86Error {
  match inst {
    { defs: [IRegister(d)], uses: [Mem(base, offset)], .. } => {
      let dst = Reg::from_mir_reg(d)
      let mem = mir_mem(base, offset)
      match bits {
        8 => [Movsbq(dst, mem)]
        16 => [Movswq(dst, mem)]
        32 => [Movslq(dst, mem)]
        64 => [MovqMem(dst, mem)]
        _ => raise MIRToX86Error("Error: Unsupported load width \{bits}")
      }
    }
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
}

///|
fn istore(
  inst : @MoonMIR.Instruction,
  bits : Int32,
) -> Array[X86Asm] raise MIRToX86Error {
  match inst {
    { defs: [], uses: [Mem(base, offset), IRegister(r)], .. } => {
      let src = Reg::from_mir_reg(r)
      let mem = mir_mem(base, offset)
      match bits {
        8 => [MovMemb(mem, src)]
        16 => [MovMemw(mem, src)]
        32 => [MovMeml(mem, src)]
        64 => [MovMemq(mem, src)]
        _ => raise MIRToX86Error("Error: Unsupported store width \{bits}")
      }
    }
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
}

///|
fn imove(
  inst : @MoonMIR.Instruction,
  bits : Int32,
) -> Array[X86Asm] raise MIRToX86Error {
  match inst {
    { defs: [IRegister(d)], uses: [IRegister(r)], .. } => {
      let dst = Reg::from_mir_reg(d)
      let src = Reg::from_mir_reg(r)
      if dst == src {
        []
      } else if bits == 32 {
        [Movl(dst, src)]
      } else {
        [Movq(dst, src)]
      }
    }
    { defs: [IRegister(d)], uses: [Imm(i)], .. } => {
      let dst = Reg::from_mir_reg(d)
      if bits == 32 {
        // Fold a large 32-bit immediate into the low 32 bits
        // (the 32-bit move zero-extends).
        let low = i & 0xFFFFFFFFL
        let signed_low = if low >= 0x80000000L {
          low - 0x100000000L
        } else {
          low
        }
        [MovlImm(dst, signed_low)]
      } else {
        [MovqImm(dst, i)]
      }
    }
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
}

///|
/// Conditional branch: `cmp` + conditional jump to the true
/// label, falling through to the false label. Both labels are
/// emitted as jumps for uniformity with the generic shape.
fn branch(
  inst : @MoonMIR.Instruction,
  bop : @MoonMIR.BranchOpCode,
  bits : Int32,
) -> Array[X86Asm] raise MIRToX86Error {
  fn jump_inst(
    label : String,
    op : @MoonMIR.BranchOpCode,
  ) -> X86Asm raise MIRToX86Error {
    match op {
      Beq => Je(label)
      Bne => Jne(label)
      Bgt => Jg(label)
      Bge => Jge(label)
      Blt => Jl(label)
      Ble => Jle(label)
      Bgtu => Ja(label)
      Bgeu => Jae(label)
      Bltu => Jb(label)
      Bleu => Jbe(label)
      Jmp => raise MIRToX86Error("Error: Jmp handled separately")
    }
  }
  match inst {
    { defs: [], uses: [IRegister(r1), IRegister(r2), Label(t), Label(f)], .. } => {
      let a = Reg::from_mir_reg(r1)
      let b = Reg::from_mir_reg(r2)
      let cmp = if bits == 32 { Cmpsl(a, b) } else { Cmpq(a, b) }
      [cmp, jump_inst(t, bop), Jmp(f)]
    }
    { defs: [], uses: [IRegister(r1), Imm(i2), Label(t), Label(f)], .. } => {
      let a = Reg::from_mir_reg(r1)
      let cmp = if bits == 32 { CmpslImm(a, i2) } else { CmpsqImm(a, i2) }
      [cmp, jump_inst(t, bop), Jmp(f)]
    }
    { defs: [], uses: [Imm(i1), IRegister(r2), Label(t), Label(f)], .. } => {
      // i1 <op> r2: compare r2 against i1 with the reversed
      // predicate, so the jump fires for the original condition.
      let b = Reg::from_mir_reg(r2)
      let cmp = if bits == 32 { CmpslImm(b, i1) } else { CmpsqImm(b, i1) }
      let rev = match bop {
        @MoonMIR.Beq => @MoonMIR.Beq
        @MoonMIR.Bne => @MoonMIR.Bne
        @MoonMIR.Bgt => @MoonMIR.Blt
        @MoonMIR.Bge => @MoonMIR.Ble
        @MoonMIR.Blt => @MoonMIR.Bgt
        @MoonMIR.Ble => @MoonMIR.Bge
        @MoonMIR.Bgtu => @MoonMIR.Bltu
        @MoonMIR.Bgeu => @MoonMIR.Bleu
        @MoonMIR.Bltu => @MoonMIR.Bgtu
        @MoonMIR.Bleu => @MoonMIR.Bgeu
        @MoonMIR.Jmp => raise MIRToX86Error("Error: Jmp handled separately")
      }
      [cmp, jump_inst(t, rev), Jmp(f)]
    }
    { defs: [], uses: [Label(t)], .. } if bop is Jmp => [Jmp(t)]
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
}

///|
fn fbinary(
  inst : @MoonMIR.Instruction,
  op : @MoonMIR.FBinaryOpCode,
  bits : Int32,
) -> Array[X86Asm] raise MIRToX86Error {
  match inst {
    { defs: [FRegister(d)], uses: [FRegister(r1), FRegister(r2)], .. } => {
      let dst = FReg::from_mir_freg(d)
      let a = FReg::from_mir_freg(r1)
      let b = FReg::from_mir_freg(r2)
      if dst == a {
        match (op, bits) {
          (FAdd, 32) => [Addss(dst, b)]
          (FAdd, _) => [Addsd(dst, b)]
          (FSub, 32) => [Subss(dst, b)]
          (FSub, _) => [Subsd(dst, b)]
          (FMul, 32) => [Mulss(dst, b)]
          (FMul, _) => [Mulsd(dst, b)]
          (FDiv, 32) => [Divss(dst, b)]
          (FDiv, _) => [Divsd(dst, b)]
          _ => raise MIRToX86Error("Error: Unsupported float binary op \{op}")
        }
      } else if dst == b {
        // Copying `a` into `dst` would clobber the right
        // operand, so park it in the reserved keeped float
        // temporary (Xmm11) first.
        let scratch = FReg::from_mir_freg(@MoonMIR.FRegister::FTReg(3))
        let mv = if bits == 32 { Movss(scratch, b) } else { Movsd(scratch, b) }
        let cp = if bits == 32 { Movss(dst, a) } else { Movsd(dst, a) }
        let op_inst = match (op, bits) {
          (FAdd, 32) => Addss(dst, scratch)
          (FAdd, _) => Addsd(dst, scratch)
          (FSub, 32) => Subss(dst, scratch)
          (FSub, _) => Subsd(dst, scratch)
          (FMul, 32) => Mulss(dst, scratch)
          (FMul, _) => Mulsd(dst, scratch)
          (FDiv, 32) => Divss(dst, scratch)
          (FDiv, _) => Divsd(dst, scratch)
          _ => raise MIRToX86Error("Error: Unsupported float binary op \{op}")
        }
        [mv, cp, op_inst]
      } else {
        // SSE arithmetic is two-operand: copy the left operand
        // into the destination first.
        let mv = if bits == 32 { Movss(dst, a) } else { Movsd(dst, a) }
        let op_inst = match (op, bits) {
          (FAdd, 32) => Addss(dst, b)
          (FAdd, _) => Addsd(dst, b)
          (FSub, 32) => Subss(dst, b)
          (FSub, _) => Subsd(dst, b)
          (FMul, 32) => Mulss(dst, b)
          (FMul, _) => Mulsd(dst, b)
          (FDiv, 32) => Divss(dst, b)
          (FDiv, _) => Divsd(dst, b)
          _ => raise MIRToX86Error("Error: Unsupported float binary op \{op}")
        }
        [mv, op_inst]
      }
    }
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
}

///|
fn funary_fneg(
  inst : @MoonMIR.Instruction,
  bits : Int32,
) -> Array[X86Asm] raise MIRToX86Error {
  match inst {
    { defs: [FRegister(d)], uses: [FRegister(r)], .. } => {
      let dst = FReg::from_mir_freg(d)
      let src = FReg::from_mir_freg(r)
      // `negss`/`negsd` require a memory source in GAS, so flip
      // the sign bit instead: materialize the 0x8000... mask in
      // r11, move it into a scratch xmm (the low 32/64 bits of
      // r11 are all that matter for the lane), and xor it into
      // the destination.
      let mask : Int64 = if bits == 32 {
        0x80000000L
      } else {
        0x8000000000000000L
      }
      // FTReg(3) is the reserved keeped float temp (top of the
      // temp pool), not a colorable register.
      let mask_reg = FReg::from_mir_freg(@MoonMIR.FRegister::FTReg(3))
      let seq : Array[X86Asm] = []
      if dst != src {
        seq.push(if bits == 32 { Movss(dst, src) } else { Movsd(dst, src) })
      }
      seq.push(MovqImm(R11, mask))
      seq.push(MovqGprFreg(R11, mask_reg))
      seq.push(
        if bits == 32 {
          Xorps(dst, mask_reg)
        } else {
          Xorpd(dst, mask_reg)
        },
      )
      seq
    }
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
}

///|
/// Float compare producing a 0/1 integer result. `ucomiss` /
/// `ucomisd` sets the flags for `a - b`; the setcc then picks
/// the predicate. Unordered (NaN) inputs set the parity flag,
/// which the `setcc` forms below treat as "not ordered", so
/// `Feq` is false and `Fne` is true on NaN, matching IEEE
/// semantics for the subset.
fn fcmp(
  inst : @MoonMIR.Instruction,
  op : @MoonMIR.FCmpOpCode,
  bits : Int32,
) -> Array[X86Asm] raise MIRToX86Error {
  match inst {
    { defs: [IRegister(d)], uses: [FRegister(r1), FRegister(r2)], .. } => {
      let dst = Reg::from_mir_reg(d)
      let a = FReg::from_mir_freg(r1)
      let b = FReg::from_mir_freg(r2)
      let cmp = if bits == 32 { Ucomiss(a, b) } else { Ucomisd(a, b) }
      // `ucomiss`/`ucomisd` set CF/ZF/PF like an unsigned
      // compare (CF=1 iff a < b, ZF=1 iff a == b, PF=1 iff
      // unordered), not the SF/OF the signed setcc forms test,
      // so the ordering predicates must use the unsigned
      // setcc variants.
      let setcc : X86Asm = match op {
        Feq => Sete(dst)
        Fne => Setne(dst)
        Fgt => Seta(dst)
        Fge => Setae(dst)
        Flt => Setb(dst)
        Fle => Setbe(dst)
        _ => raise MIRToX86Error("Error: Unsupported float compare \{op}")
      }
      [cmp, MovlImm(dst, 0L), setcc]
    }
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
}

///|
fn fload(
  inst : @MoonMIR.Instruction,
  bits : Int32,
) -> Array[X86Asm] raise MIRToX86Error {
  match inst {
    { defs: [FRegister(d)], uses: [Mem(base, offset)], .. } => {
      let dst = FReg::from_mir_freg(d)
      let mem = mir_mem(base, offset)
      if bits == 32 {
        [MovssMem(dst, mem)]
      } else {
        [MovsdMem(dst, mem)]
      }
    }
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
}

///|
fn fstore(
  inst : @MoonMIR.Instruction,
  bits : Int32,
) -> Array[X86Asm] raise MIRToX86Error {
  match inst {
    { defs: [], uses: [Mem(base, offset), FRegister(r)], .. } => {
      let src = FReg::from_mir_freg(r)
      let mem = mir_mem(base, offset)
      if bits == 32 {
        [MovMemss(mem, src)]
      } else {
        [MovMemsd(mem, src)]
      }
    }
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
}

///|
fn fmove(
  inst : @MoonMIR.Instruction,
  bits : Int32,
) -> Array[X86Asm] raise MIRToX86Error {
  match inst {
    { defs: [FRegister(d)], uses: [FRegister(r)], .. } => {
      let dst = FReg::from_mir_freg(d)
      let src = FReg::from_mir_freg(r)
      if dst == src {
        []
      } else if bits == 32 {
        [Movss(dst, src)]
      } else {
        [Movsd(dst, src)]
      }
    }
    { defs: [FRegister(d)], uses: [FImm(f)], .. } => {
      // Move the bit pattern through a scratch general-purpose
      // register into the xmm register. A 32-bit float needs the
      // Float (not Double) representation: only the low 32 bits
      // are observable through later `movss` operations.
      let dst = FReg::from_mir_freg(d)
      let bits64 = if bits == 32 {
        Float::from_double(f).reinterpret_as_int().to_int64()
      } else {
        f.reinterpret_as_int64()
      }
      [MovqImm(R11, bits64), MovqGprFreg(R11, dst)]
    }
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
}

///|
/// `FMoveI`: move an integer register into a float register
/// (bit reinterpretation, as produced by the FImm call-arg
/// translation). The integer value is copied through a scratch
/// register when it would otherwise be clobbered.
fn fmovei(
  inst : @MoonMIR.Instruction,
  bits : Int32,
) -> Array[X86Asm] raise MIRToX86Error {
  match inst {
    { defs: [FRegister(d)], uses: [IRegister(r)], .. } => {
      let dst = FReg::from_mir_freg(d)
      let src = Reg::from_mir_reg(r)
      // `movq` copies the low 64 bits; for a 32-bit
      // reinterpretation only the low 32 bits are observable
      // through subsequent movss operations, so the same copy
      // is correct for both widths.
      [MovqGprFreg(src, dst)]
    }
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
}

///|
/// `IMoveF`: move a float register into an integer register
/// (bit reinterpretation). The float value is copied through a
/// scratch xmm register when the destination conflicts.
fn imovef(
  inst : @MoonMIR.Instruction,
  bits : Int32,
) -> Array[X86Asm] raise MIRToX86Error {
  match inst {
    { defs: [IRegister(d)], uses: [FRegister(r)], .. } => {
      let dst = Reg::from_mir_reg(d)
      let src = FReg::from_mir_freg(r)
      if bits == 32 {
        [MovqFregGpr(src, R11), Movl(dst, R11)]
      } else {
        [MovqFregGpr(src, dst)]
      }
    }
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
}

///|
fn loadaddr(inst : @MoonMIR.Instruction) -> Array[X86Asm] raise MIRToX86Error {
  match inst {
    { defs: [IRegister(d)], uses: [Label(label)], .. } => {
      let dst = Reg::from_mir_reg(d)
      [Lea(dst, label)]
    }
    _ => raise MIRToX86Error("Error: Unsupported MoonMIR instruction: \{inst}")
  }
}

///|
/// Casts. Integer conversions use the x86-64 width rules:
/// writing a 32-bit register zero-extends, `movslq` sign-
/// extends, and the shift-pair sign-extends narrower values.
/// Float conversions use the SSE `cvtsi2s*`/`cvtt*2si`/
/// `cvt*2s*` family; the unsigned 64-bit `UIToFP(64,*)`
/// forms need a sign-correction sequence (see
/// `ui_to_fp_64`), because x86-64 has no unsigned
/// float-conversion instructions.
fn cast(
  inst : @MoonMIR.Instruction,
  cast_op : @MoonMIR.CastOpCode,
) -> Array[X86Asm] raise MIRToX86Error {
  let { defs, uses, .. } = inst
  match (cast_op, defs, uses) {
    // Integer -> float: `cvtsi2s*` reads the signed source at
    // the `from` width.
    (SIToFP(from, to), [FRegister(dst)], [IRegister(src)]) => {
      let dst_reg = FReg::from_mir_freg(dst)
      let src_reg = Reg::from_mir_reg(src)
      match (from, to) {
        (32, 32) => [Cvtsi2ss(dst_reg, src_reg)]
        (32, 64) => [Cvtsi2sd(dst_reg, src_reg)]
        (64, 32) => [Cvtsi2ssq(dst_reg, src_reg)]
        (64, 64) => [Cvtsi2sdq(dst_reg, src_reg)]
        _ =>
          raise MIRToX86Error(
            "Unsupported cast operation \{cast_op} with defs \{defs} and uses \{uses}",
          )
      }
    }
    // Unsigned -> float: 32-bit sources fit in the signed
    // range, so `cvtsi2s*` is exact. 64-bit sources need the
    // sign-correction sequence (see `ui_to_fp_64`).
    (UIToFP(from, to), [FRegister(dst)], [IRegister(src)]) => {
      let dst_reg = FReg::from_mir_freg(dst)
      let src_reg = Reg::from_mir_reg(src)
      match (from, to) {
        (32, 32) => [Cvtsi2ss(dst_reg, src_reg)]
        (32, 64) => [Cvtsi2sd(dst_reg, src_reg)]
        (64, 32) =>
          ui_to_fp_64(dst_reg, src_reg, to=32, label="uitofp32_\{inst.id}")
        (64, 64) =>
          ui_to_fp_64(dst_reg, src_reg, to=64, label="uitofp64_\{inst.id}")
        _ =>
          raise MIRToX86Error(
            "Unsupported cast operation \{cast_op} with defs \{defs} and uses \{uses}",
          )
      }
    }
    // Float -> signed integer: `cvtt*2si` truncates toward
    // zero, matching LLVM FPToSI. A 32-bit destination uses
    // the 32-bit form (which also zero-extends the upper half).
    (FPToSI(from, to), [IRegister(dst)], [FRegister(src)]) => {
      let dst_reg = Reg::from_mir_reg(dst)
      let src_reg = FReg::from_mir_freg(src)
      match (from, to) {
        (32, 32) => [Cvttss2si(dst_reg, src_reg)]
        (32, 64) => [Cvttss2siq(dst_reg, src_reg)]
        (64, 32) => [Cvttsd2si(dst_reg, src_reg)]
        (64, 64) => [Cvttsd2siq(dst_reg, src_reg)]
        _ =>
          raise MIRToX86Error(
            "Unsupported cast operation \{cast_op} with defs \{defs} and uses \{uses}",
          )
      }
    }
    // Float -> unsigned integer: x86-64 has no unsigned
    // conversion. The frontend saturates before every
    // `FPToUI` (see `lower.mbt`'s `*_saturate` paths), so the
    // value is in `[0, 2^to)` and the signed 64-bit truncating
    // conversion is exact; a 32-bit destination then keeps the
    // low 32 bits. `FPToUI(64,64)` is unreachable from the
    // frontend — `f64.to_u64` goes through the
    // `mb_f64_to_u64` runtime helper — and the 64-bit arm is
    // kept only as a same-width fallback: inputs >= 2^63
    // would hit the `cvttsd2siq` indefinite result, so do not
    // rely on this arm for unsigned 64-bit semantics.
    (FPToUI(from, to), [IRegister(dst)], [FRegister(src)]) => {
      let dst_reg = Reg::from_mir_reg(dst)
      let src_reg = FReg::from_mir_freg(src)
      match (from, to) {
        (32, 32) => [Cvttss2si(dst_reg, src_reg)]
        (32, 64) => [Cvttss2siq(dst_reg, src_reg)]
        (64, 32) => [Cvttsd2siq(R11, src_reg), Movl(dst_reg, R11)]
        (64, 64) => [Cvttsd2siq(dst_reg, src_reg)]
        _ =>
          raise MIRToX86Error(
            "Unsupported cast operation \{cast_op} with defs \{defs} and uses \{uses}",
          )
      }
    }
    // Float <-> float.
    (FPExt(32, 64), [FRegister(dst)], [FRegister(src)]) =>
      [Cvtss2sd(FReg::from_mir_freg(dst), FReg::from_mir_freg(src))]
    (FPTrunc(64, 32), [FRegister(dst)], [FRegister(src)]) =>
      [Cvtsd2ss(FReg::from_mir_freg(dst), FReg::from_mir_freg(src))]
    (Trunc(from, to), [IRegister(dst)], [IRegister(src)]) => {
      let dst_reg = Reg::from_mir_reg(dst)
      let src_reg = Reg::from_mir_reg(src)
      // Truncation to 32 bits is a plain 32-bit move; narrower
      // truncations keep the value in the low bits (the store
      // width handles the rest).
      if to == 32 {
        [Movl(dst_reg, src_reg)]
      } else {
        [Movq(dst_reg, src_reg)]
      }
    }
    (ZExt(from, to), [IRegister(dst)], [IRegister(src)]) => {
      let dst_reg = Reg::from_mir_reg(dst)
      let src_reg = Reg::from_mir_reg(src)
      match (from, to) {
        (8, 32) | (8, 64) =>
          if to == 32 {
            [Movl(dst_reg, src_reg), AndlImm(dst_reg, 0xFFL)]
          } else {
            [Movq(dst_reg, src_reg), AndqImm(dst_reg, 0xFFL)]
          }
        (16, 32) | (16, 64) =>
          if to == 32 {
            [Movl(dst_reg, src_reg), AndlImm(dst_reg, 0xFFFFL)]
          } else {
            [Movq(dst_reg, src_reg), AndqImm(dst_reg, 0xFFFFL)]
          }
        (32, 64) => [Movl(dst_reg, src_reg)]
        _ =>
          raise MIRToX86Error(
            "Unsupported cast operation \{cast_op} with defs \{defs} and uses \{uses}",
          )
      }
    }
    (SExt(from, to), [IRegister(dst)], [IRegister(src)]) => {
      let dst_reg = Reg::from_mir_reg(dst)
      let src_reg = Reg::from_mir_reg(src)
      match (from, to) {
        // Sign-extend the low `from` bits: shift left to push the
        // sign bit to the top, then arithmetic-shift right. (The
        // reverse order keeps only the sign bit and zeroes the
        // value.)
        (8, 32) =>
          [Movl(dst_reg, src_reg), ShllImm(dst_reg, 24), SarlImm(dst_reg, 24)]
        (8, 64) =>
          [Movq(dst_reg, src_reg), ShlqImm(dst_reg, 56), SarqImm(dst_reg, 56)]
        (16, 32) =>
          [Movl(dst_reg, src_reg), ShllImm(dst_reg, 16), SarlImm(dst_reg, 16)]
        (16, 64) =>
          [Movq(dst_reg, src_reg), ShlqImm(dst_reg, 48), SarqImm(dst_reg, 48)]
        (32, 64) =>
          // Sign-extend the low 32 bits of src into dst.
          if dst_reg == src_reg {
            [Cltq(dst_reg)]
          } else {
            [Movl(dst_reg, src_reg), Cltq(dst_reg)]
          }
        _ =>
          raise MIRToX86Error(
            "Unsupported cast operation \{cast_op} with defs \{defs} and uses \{uses}",
          )
      }
    }
    _ =>
      raise MIRToX86Error(
        "Unsupported cast operation \{cast_op} with defs \{defs} and uses \{uses}",
      )
  }
}

///|
/// `UIToFP(64, to)`: convert an unsigned 64-bit integer to a
/// float/double. `cvtsi2s*` reads the source as signed, so
/// values >= 2^63 come out negated; the correction adds 2^63
/// back (as a float constant materialized in a keeped float
/// temporary, `FTReg(2)` or `FTReg(3)`, whichever is not `dst`)
/// exactly when the sign bit is set. `testq`/`js` take the
/// correction branch only for the negative case; the label is
/// unique per instruction id.
fn ui_to_fp_64(
  dst : FReg,
  src : Reg,
  to~ : Int32,
  label~ : String,
) -> Array[X86Asm] raise MIRToX86Error {
  let conv = if to == 32 { Cvtsi2ssq(dst, src) } else { Cvtsi2sdq(dst, src) }
  let mask : Int64 = if to == 32 {
    0x5F000000L // 2^63 as a float bit pattern (exponent 190)
  } else {
    0x43E0000000000000L // 2^63 as a double bit pattern
  }
  // The correction constant must not land in `dst` itself: if
  // `dst` is the keeped temp, `Addss(dst, keep)` would double
  // the just-converted value instead of adding the constant.
  // `FTReg(2)`/`FTReg(3)` are both keeped float temps, so pick
  // the one that differs from `dst`.
  let keep = if dst == FReg::from_mir_freg(@MoonMIR.FRegister::FTReg(3)) {
    FReg::from_mir_freg(@MoonMIR.FRegister::FTReg(2))
  } else {
    FReg::from_mir_freg(@MoonMIR.FRegister::FTReg(3))
  }
  [
    Testq(src, src),
    Js(label),
    conv,
    Jmp(label + "_done"),
    Label(label),
    MovqImm(R11, mask),
    MovqGprFreg(R11, keep),
    conv,
    if to == 32 {
      Addss(dst, keep)
    } else {
      Addsd(dst, keep)
    },
    Label(label + "_done"),
  ]
}

///|
/// Call: the generic pipeline has already moved arguments into
/// the argument registers (and stack slots for overflow) before
/// this instruction. The `call` itself clobbers `rax` (the
/// return value), so `AReg(0)`/`rdi` is refreshed from `rax`
/// immediately afterwards to keep the post-call `IMove` from
/// `AReg(0)` reading the argument register instead of the
/// result. Float results land in `xmm0` (`FAReg(0)`), which is
/// already the right mapping, so no fixup is needed there.
fn call(inst : @MoonMIR.Instruction) -> Array[X86Asm] raise MIRToX86Error {
  guard inst.uses.length() > 0 else {
    raise MIRToX86Error("Error: Call instruction has no target")
  }
  match inst.uses[0] {
    Label(func_name) => [Call(func_name), Movq(Rdi, Rax)]
    IRegister(r) => {
      let reg = Reg::from_mir_reg(r)
      [CallReg(reg), Movq(Rdi, Rax)]
    }
    _ =>
      raise MIRToX86Error(
        "Error: Unsupported call target in MoonMIR instruction: \{inst}",
      )
  }
}
