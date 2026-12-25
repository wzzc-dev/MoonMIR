///|
/// Guard test: `Intrinsic` instructions are unreachable from
/// the frontend (every `#intrinsic` is expanded by
/// `frontend/lower.mbt` into ordinary LLVM IR), so legalize
/// must keep rejecting them loudly instead of inventing
/// semantics for an opcode no producer emits.
test "legalize rejects Intrinsic instructions" {
  let mod = Module::new(ArchConfig::x86_64())
  let func = mod.add_function("intrinsic_guard", [], false)
  let entry = func.append_basic_block("entry")
  let inst = Instruction::new(Intrinsic("%v128.v128_and"), [], [], entry)
  entry.push(inst)
  let raised = try {
    let _ = inst.legalize()
    false
  } catch {
    LegalizeError(_) => true
    _ => false
  }
  assert_true(raised)
}

///|
/// Regression test for the fp-relative `IMove` legalization gap
/// that blocked the x86_64 acceptance program. After register
/// allocation, a value can be materialized from a frame slot
/// with an `IMove` whose use is `Mem(FramePtr, offset)` (e.g.
/// `a0 = move.i64 (fp + 8)`); legalize used to raise
/// `Unhandled IMove legalization case` on that shape. The
/// HashMap[String, Int] set+remove+contains repro in the
/// frontend hit exactly this. Such a move is an integer load,
/// so legalize now lowers it to `ILoad`.
test "legalize lowers IMove from a frame-relative Mem to ILoad" {
  let mod = Module::new(ArchConfig::x86_64())
  let func = mod.add_function("fp_imove", [], false)
  let entry = func.append_basic_block("entry")
  let dst = func.new_virtual_reg()
  let inst = Instruction::new(
    IMove(64),
    [Operand::IRegister(dst)],
    [Operand::Mem(FramePtr, 8L)],
    entry,
  )
  entry.push(inst)

  let lowered = inst.legalize() catch {
    LegalizeError(msg) => {
      println("unexpected LegalizeError: \{msg}")
      panic()
    }
    _ => {
      println("unexpected error")
      panic()
    }
  }
  assert_eq(lowered.length(), 1)
  match lowered[0] {
    {
      opcode: ILoad(64),
      defs: [Operand::IRegister(d)],
      uses: [Operand::Mem(FramePtr, 8L)],
      ..
    } => assert_true(d == dst)
    _ => {
      println("expected ILoad(64) from Mem(FramePtr, 8), got \{lowered[0]}")
      panic()
    }
  }
}

///|
/// Regression test for spilled call targets: register
/// allocation can leave a `Call` whose first use is a `Mem`
/// spill slot instead of a register. Legalize must load the
/// target into the reserved keeped temporary before the call.
test "legalize loads a Mem call target into the keeped temporary" {
  let mod = Module::new(ArchConfig::x86_64())
  let func = mod.add_function("mem_call", [], false)
  let entry = func.append_basic_block("entry")
  let arg = func.new_virtual_reg()
  let inst = Instruction::new(
    Call,
    [],
    [Operand::Mem(FramePtrPrim, 16L), Operand::IRegister(arg)],
    entry,
  )
  entry.push(inst)

  let lowered = inst.legalize() catch {
    LegalizeError(msg) => {
      println("unexpected LegalizeError: \{msg}")
      panic()
    }
    _ => {
      println("unexpected error")
      panic()
    }
  }
  assert_eq(lowered.length(), 2)
  match lowered[0] {
    {
      opcode: ILoad(64),
      defs: [Operand::IRegister(keep)],
      uses: [Operand::Mem(FramePtrPrim, 16L)],
      ..
    } =>
      match lowered[1] {
        {
          opcode: Call,
          uses: [Operand::IRegister(keep2), Operand::IRegister(a)],
          ..
        } => assert_true(keep == keep2 && a == arg)
        _ => {
          println("expected Call with register target, got \{lowered[1]}")
          panic()
        }
      }
    _ => {
      println("expected ILoad(64) of the spill slot, got \{lowered[0]}")
      panic()
    }
  }
}

///|
/// Regression test for spill-slot width mismatch: a 32-bit
/// `IMove` into a memory slot used to be legalized to a 32-bit
/// store, leaving stale upper bits in the 8-byte spill slot; a
/// later 64-bit `IMove` from the same slot then read garbage.
/// Memory destinations are now always written as a full 64-bit
/// slot, sign-extending narrow values first. The HashMap
/// `hashset_intersection_contains` acceptance case hit exactly
/// this on x86_64 (`movl` store, then `movq` load).
test "legalize stores a 32-bit reg-sourced IMove to memory as 64-bit sign-extended" {
  let mod = Module::new(ArchConfig::x86_64())
  let func = mod.add_function("spill32_reg", [], false)
  let entry = func.append_basic_block("entry")
  let src = func.new_virtual_reg()
  let inst = Instruction::new(
    IMove(32),
    [Operand::Mem(FramePtrPrim, 24L)],
    [Operand::IRegister(src)],
    entry,
  )
  entry.push(inst)

  let lowered = inst.legalize() catch {
    LegalizeError(msg) => {
      println("unexpected LegalizeError: \{msg}")
      panic()
    }
    _ => {
      println("unexpected error")
      panic()
    }
  }
  assert_eq(lowered.length(), 3)
  match lowered[0] {
    {
      opcode: IMove(32),
      defs: [Operand::IRegister(v1)],
      uses: [Operand::IRegister(s)],
      ..
    } => {
      assert_true(s == src)
      match lowered[1] {
        {
          opcode: Cast(SExt(32, 64)),
          defs: [Operand::IRegister(v2)],
          uses: [Operand::IRegister(s2)],
          ..
        } => {
          assert_true(s2 == v1 && v1 != v2)
          match lowered[2] {
            {
              opcode: IStore(64),
              uses: [Operand::Mem(FramePtrPrim, 24L), Operand::IRegister(s3)],
              ..
            } => assert_true(s3 == v2)
            _ => {
              println(
                "expected IStore(64) to the spill slot, got \{lowered[2]}",
              )
              panic()
            }
          }
        }
        _ => {
          println("expected SExt(32, 64), got \{lowered[1]}")
          panic()
        }
      }
    }
    _ => {
      println("expected IMove(32) into a keeped temp, got \{lowered[0]}")
      panic()
    }
  }
}

///|
/// Same width-normalization for an immediate-sourced narrow
/// `IMove` to memory: the immediate is materialized, sign-
/// extended to 64 bits, and stored as a full 64-bit slot.
test "legalize stores an 8-bit immediate IMove to memory as 64-bit sign-extended" {
  let mod = Module::new(ArchConfig::x86_64())
  let func = mod.add_function("spill8_imm", [], false)
  let entry = func.append_basic_block("entry")
  let inst = Instruction::new(
    IMove(8),
    [Operand::Mem(FramePtrPrim, 8L)],
    [Operand::Imm(-1L)],
    entry,
  )
  entry.push(inst)

  let lowered = inst.legalize() catch {
    LegalizeError(msg) => {
      println("unexpected LegalizeError: \{msg}")
      panic()
    }
    _ => {
      println("unexpected error")
      panic()
    }
  }
  assert_eq(lowered.length(), 3)
  match lowered[0] {
    {
      opcode: IMove(8),
      defs: [Operand::IRegister(v1)],
      uses: [Operand::Imm(-1L)],
      ..
    } =>
      match lowered[1] {
        {
          opcode: Cast(SExt(8, 64)),
          defs: [Operand::IRegister(v2)],
          uses: [Operand::IRegister(s2)],
          ..
        } => {
          assert_true(s2 == v1 && v1 != v2)
          match lowered[2] {
            {
              opcode: IStore(64),
              uses: [Operand::Mem(FramePtrPrim, 8L), Operand::IRegister(s3)],
              ..
            } => assert_true(s3 == v2)
            _ => {
              println(
                "expected IStore(64) to the spill slot, got \{lowered[2]}",
              )
              panic()
            }
          }
        }
        _ => {
          println("expected SExt(8, 64), got \{lowered[1]}")
          panic()
        }
      }
    _ => {
      println("expected IMove(8) into a keeped temp, got \{lowered[0]}")
      panic()
    }
  }
}
