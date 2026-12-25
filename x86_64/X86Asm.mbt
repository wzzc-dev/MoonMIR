///|
/// x86-64 assembly instruction representation (AT&T syntax).
///
/// Register-width handling: a single instruction form carries both
/// the 32-bit and 64-bit spellings (`Movl` / `Movq`, `Addl` /
/// `Addq`, ...). The backend chooses the narrow form for i32
/// operations and the wide form for i64, so a write to a 32-bit
/// register zero-extends into the full 64-bit register for free
/// (the x86-64 rule). Memory operands are always explicit: `Mem`
/// renders as `disp(base)` in AT&T syntax; `disp` is a signed
/// byte offset that the assembler accepts without restriction.

///|
#derive(Eq, Compare, Hash)
pub(all) struct Mem {
  base : Reg
  offset : Int64
}

///|
pub impl Show for Mem with fn output(self, logger) {
  let { base, offset, } = self
  logger.write_string("\{offset}(\{base})")
}

///|
/// x86-64 general-purpose registers. `Rax` doubles as the return
/// value register and as the division scratch register; `Rsp` is
/// the stack pointer and `Rbp` the frame pointer.
#derive(Eq, Compare, Hash)
pub(all) enum Reg {
  Rax
  Rbx
  Rcx
  Rdx
  Rsi
  Rdi
  Rbp
  Rsp
  R8
  R9
  R10
  R11
  R12
  R13
  R14
  R15
}

///|
pub impl Show for Reg with fn output(self, logger) {
  let s = match self {
    Rax => "%rax"
    Rbx => "%rbx"
    Rcx => "%rcx"
    Rdx => "%rdx"
    Rsi => "%rsi"
    Rdi => "%rdi"
    Rbp => "%rbp"
    Rsp => "%rsp"
    R8 => "%r8"
    R9 => "%r9"
    R10 => "%r10"
    R11 => "%r11"
    R12 => "%r12"
    R13 => "%r13"
    R14 => "%r14"
    R15 => "%r15"
  }
  logger.write_string(s)
}

///|
/// The 32-bit spelling of a general-purpose register
/// (`%eax`, `%r8d`, ...), used by the `*l` instruction forms.
fn Reg::show32(self : Reg) -> String {
  match self {
    Rax => "%eax"
    Rbx => "%ebx"
    Rcx => "%ecx"
    Rdx => "%edx"
    Rsi => "%esi"
    Rdi => "%edi"
    Rbp => "%ebp"
    Rsp => "%esp"
    R8 => "%r8d"
    R9 => "%r9d"
    R10 => "%r10d"
    R11 => "%r11d"
    R12 => "%r12d"
    R13 => "%r13d"
    R14 => "%r14d"
    R15 => "%r15d"
  }
}

///|
/// The 8-bit spelling of a general-purpose register
/// (`%al`, `%r8b`, ...).
fn Reg::show8(self : Reg) -> String {
  match self {
    Rax => "%al"
    Rbx => "%bl"
    Rcx => "%cl"
    Rdx => "%dl"
    Rsi => "%sil"
    Rdi => "%dil"
    Rbp => "%bpl"
    Rsp => "%spl"
    R8 => "%r8b"
    R9 => "%r9b"
    R10 => "%r10b"
    R11 => "%r11b"
    R12 => "%r12b"
    R13 => "%r13b"
    R14 => "%r14b"
    R15 => "%r15b"
  }
}

///|
/// The 16-bit spelling of a general-purpose register
/// (`%ax`, `%r8w`, ...).
fn Reg::show16(self : Reg) -> String {
  match self {
    Rax => "%ax"
    Rbx => "%bx"
    Rcx => "%cx"
    Rdx => "%dx"
    Rsi => "%si"
    Rdi => "%di"
    Rbp => "%bp"
    Rsp => "%sp"
    R8 => "%r8w"
    R9 => "%r9w"
    R10 => "%r10w"
    R11 => "%r11w"
    R12 => "%r12w"
    R13 => "%r13w"
    R14 => "%r14w"
    R15 => "%r15w"
  }
}

///|
/// x86-64 vector registers, used for SSE float values.
#derive(Eq, Compare, Hash)
pub(all) enum FReg {
  Xmm0
  Xmm1
  Xmm2
  Xmm3
  Xmm4
  Xmm5
  Xmm6
  Xmm7
  Xmm8
  Xmm9
  Xmm10
  Xmm11
  Xmm12
  Xmm13
  Xmm14
  Xmm15
}

///|
pub impl Show for FReg with fn output(self, logger) {
  let s = match self {
    Xmm0 => "%xmm0"
    Xmm1 => "%xmm1"
    Xmm2 => "%xmm2"
    Xmm3 => "%xmm3"
    Xmm4 => "%xmm4"
    Xmm5 => "%xmm5"
    Xmm6 => "%xmm6"
    Xmm7 => "%xmm7"
    Xmm8 => "%xmm8"
    Xmm9 => "%xmm9"
    Xmm10 => "%xmm10"
    Xmm11 => "%xmm11"
    Xmm12 => "%xmm12"
    Xmm13 => "%xmm13"
    Xmm14 => "%xmm14"
    Xmm15 => "%xmm15"
  }
  logger.write_string(s)
}

///|
pub(all) enum X86Asm {
  Global(String)
  Asciz(String)
  Byte(Byte)
  Half(UInt16)
  Word(UInt32)
  Quad(UInt64)
  Zero(UInt32)
  Section(String)
  Label(String)
  Comment(String)

  // Moves (reg <-> reg, reg <-> imm, reg <-> memory)
  Movl(Reg, Reg)
  Movq(Reg, Reg)
  MovlImm(Reg, Int64)
  MovqImm(Reg, Int64)
  MovlMem(Reg, Mem)
  MovqMem(Reg, Mem)
  MovMeml(Mem, Reg)
  MovMemq(Mem, Reg)
  MovMemb(Mem, Reg)
  MovMemw(Mem, Reg)
  // Load with explicit sign extension from narrow memory slots
  // into a 64-bit register.
  Movsbq(Reg, Mem) // movsbl: byte -> 64-bit, sign-extended
  Movswq(Reg, Mem) // movswl: word -> 64-bit, sign-extended
  Movslq(Reg, Mem) // movslq: dword -> 64-bit, sign-extended
  // Load address of a label into a register (RIP-relative).
  Lea(Reg, String)
  // Sign-extend the low 32 bits of a register into the full
  // 64-bit register (cltq).
  Cltq(Reg)

  // Integer arithmetic, reg-reg and reg-imm.
  Addl(Reg, Reg)
  Addq(Reg, Reg)
  Subl(Reg, Reg)
  Subq(Reg, Reg)
  Imull(Reg, Reg)
  Imulq(Reg, Reg)
  Andl(Reg, Reg)
  Andq(Reg, Reg)
  Orl(Reg, Reg)
  Orq(Reg, Reg)
  Xorl(Reg, Reg)
  Xorq(Reg, Reg)
  AddlImm(Reg, Int64)
  AddqImm(Reg, Int64)
  SublImm(Reg, Int64)
  SubqImm(Reg, Int64)
  AndlImm(Reg, Int64)
  AndqImm(Reg, Int64)
  OrlImm(Reg, Int64)
  OrqImm(Reg, Int64)
  XorlImm(Reg, Int64)
  XorqImm(Reg, Int64)
  ImullImm(Reg, Int64)
  ImulqImm(Reg, Int64)
  // Shifts: the register form reads the count from %cl (the
  // low byte of Rcx); the imm form takes an immediate count.
  Shll(Reg)
  Shlq(Reg)
  Shrl(Reg)
  Shrq(Reg)
  Sarl(Reg)
  Sarq(Reg)
  ShllImm(Reg, Int64)
  ShlqImm(Reg, Int64)
  ShrlImm(Reg, Int64)
  ShrqImm(Reg, Int64)
  SarlImm(Reg, Int64)
  SarqImm(Reg, Int64)
  // Signed division / remainder: dividend in rax:rdx after the
  // sign-extension instruction, divisor in the given register,
  // quotient in rax, remainder in rdx.
  Cqo
  Cdq
  Idivl(Reg)
  Idivq(Reg)
  // Unsigned division / remainder (divl/divq): dividend in rax.
  Divl(Reg)
  Divq(Reg)
  // Compare: Cmpsl/Cmpq compare `dst` against `src` (dst - src).
  Cmpsl(Reg, Reg)
  Cmpq(Reg, Reg)
  CmpslImm(Reg, Int64)
  CmpsqImm(Reg, Int64)
  CmpslMem(Reg, Mem)
  CmpsqMem(Reg, Mem)
  // Conditional set (32-bit, zero-extending) on the result of a
  // preceding compare.
  Sete(Reg)
  Setne(Reg)
  Setg(Reg)
  Setge(Reg)
  Setl(Reg)
  Setle(Reg)
  Seta(Reg)
  Setae(Reg)
  Setb(Reg)
  Setbe(Reg)
  // Conditional jumps.
  Je(String)
  Jne(String)
  Jg(String)
  Jge(String)
  Jl(String)
  Jle(String)
  Ja(String)
  Jae(String)
  Jb(String)
  Jbe(String)
  Jmp(String)
  // Calls and returns.
  Call(String)
  CallReg(Reg)
  Ret
  // Stack / frame helpers (emitted by the prologue/epilogue
  // translation of the generic post-RA stack adjustments).
  Push(Reg)
  Pop(Reg)
  // Float moves and arithmetic (SSE).
  Movss(FReg, FReg)
  Movsd(FReg, FReg)
  MovssMem(FReg, Mem)
  MovsdMem(FReg, Mem)
  MovMemss(Mem, FReg)
  MovMemsd(Mem, FReg)
  Addss(FReg, FReg)
  Addsd(FReg, FReg)
  Subss(FReg, FReg)
  Subsd(FReg, FReg)
  Mulss(FReg, FReg)
  Mulsd(FReg, FReg)
  Divss(FReg, FReg)
  Divsd(FReg, FReg)
  Negss(FReg)
  Negsd(FReg)
  // XOR a floating-point register with a mask register (xorps /
  // xorpd): flipping the sign bit of the low lane.
  Xorps(FReg, FReg)
  Xorpd(FReg, FReg)
  // Float compare -> flags for a subsequent setcc.
  Ucomiss(FReg, FReg)
  Ucomisd(FReg, FReg)
  // Bit reinterpretation between a general-purpose register and
  // an xmm register (movq): the low 64 bits are copied.
  MovqGprFreg(Reg, FReg)
  MovqFregGpr(FReg, Reg)
  // Integer <-> floating-point conversions (SSE). The `s`/`q`
  // suffix selects the 32-/64-bit source (integer) or
  // destination (integer) operand; `cvtt` truncates toward
  // zero, matching LLVM's FPToSI/FPToUI rounding.
  Cvtsi2ss(FReg, Reg) // cvtsi2ss: 32-bit int -> float
  Cvtsi2sd(FReg, Reg) // cvtsi2sd: 32-bit int -> double
  Cvtsi2ssq(FReg, Reg) // cvtsi2ss: 64-bit int -> float
  Cvtsi2sdq(FReg, Reg) // cvtsi2sd: 64-bit int -> double
  Cvttss2si(Reg, FReg) // cvttss2si: float -> 32-bit int
  Cvttss2siq(Reg, FReg) // cvttss2si: float -> 64-bit int
  Cvttsd2si(Reg, FReg) // cvttsd2si: double -> 32-bit int
  Cvttsd2siq(Reg, FReg) // cvttsd2si: double -> 64-bit int
  // Float <-> float conversions.
  Cvtss2sd(FReg, FReg) // cvtss2sd: float -> double
  Cvtsd2ss(FReg, FReg) // cvtsd2ss: double -> float
  // `testq` (sign test for the UIToFP(64,64) correction) and
  // the sign conditional jumps used by that sequence.
  Testq(Reg, Reg)
  Js(String)
  Jns(String)
}

///|
pub impl Show for X86Asm with fn output(self, logger) {
  match self {
    Label(name) => {
      logger.write_string("\{name}:")
      return
    }
    Comment(text) => {
      logger.write_string("# \{text}")
      return
    }
    Global(name) => {
      logger.write_string(".global \{name}")
      return
    }
    Section(name) => {
      logger.write_string(".section \{name}")
      return
    }
    _ => ()
  }
  let s = match self {
    Movl(dst, src) => "movl " + src.show32() + ", " + dst.show32()
    Movq(dst, src) => "movq \{src}, \{dst}"
    MovlImm(dst, imm) => "movl $" + imm.to_string() + ", " + dst.show32()
    MovqImm(dst, imm) => "movq $" + imm.to_string() + ", " + dst.to_string()
    MovlMem(dst, mem) => "movl " + mem.to_string() + ", " + dst.show32()
    MovqMem(dst, mem) => "movq \{mem}, \{dst}"
    MovMeml(mem, src) => "movl " + src.show32() + ", " + mem.to_string()
    MovMemq(mem, src) => "movq \{src}, \{mem}"
    MovMemb(mem, src) => "movb " + src.show8() + ", " + mem.to_string()
    MovMemw(mem, src) => "movw " + src.show16() + ", " + mem.to_string()
    // Sign-extending loads name the 32-bit register: the
    // instruction writes the full 64-bit register (zero/sign
    // extension), but the assembler requires the `l` spelling.
    Movsbq(dst, mem) => "movsbl " + mem.to_string() + ", " + dst.show32()
    Movswq(dst, mem) => "movswl " + mem.to_string() + ", " + dst.show32()
    // `movslq` (dword source) takes the 64-bit destination.
    Movslq(dst, mem) => "movslq \{mem}, \{dst}"
    Lea(dst, label) => "leaq \{label}(%rip), \{dst}"
    // Sign-extend the low 32 bits into the 64-bit register:
    // `movslq %esi, %rsi` (GAS has no `cltq` mnemonic).
    Cltq(r) => "movslq " + r.show32() + ", " + r.to_string()
    Addl(dst, src) => "addl " + src.show32() + ", " + dst.show32()
    Addq(dst, src) => "addq \{src}, \{dst}"
    Subl(dst, src) => "subl " + src.show32() + ", " + dst.show32()
    Subq(dst, src) => "subq \{src}, \{dst}"
    Imull(dst, src) => "imull " + src.show32() + ", " + dst.show32()
    Imulq(dst, src) => "imulq \{src}, \{dst}"
    Andl(dst, src) => "andl " + src.show32() + ", " + dst.show32()
    Andq(dst, src) => "andq \{src}, \{dst}"
    Orl(dst, src) => "orl " + src.show32() + ", " + dst.show32()
    Orq(dst, src) => "orq \{src}, \{dst}"
    Xorl(dst, src) => "xorl " + src.show32() + ", " + dst.show32()
    Xorq(dst, src) => "xorq \{src}, \{dst}"
    AddlImm(dst, imm) => "addl $" + imm.to_string() + ", " + dst.show32()
    AddqImm(dst, imm) => "addq $" + imm.to_string() + ", " + dst.to_string()
    SublImm(dst, imm) => "subl $" + imm.to_string() + ", " + dst.show32()
    SubqImm(dst, imm) => "subq $" + imm.to_string() + ", " + dst.to_string()
    AndlImm(dst, imm) => "andl $" + imm.to_string() + ", " + dst.show32()
    AndqImm(dst, imm) => "andq $" + imm.to_string() + ", " + dst.to_string()
    OrlImm(dst, imm) => "orl $" + imm.to_string() + ", " + dst.show32()
    OrqImm(dst, imm) => "orq $" + imm.to_string() + ", " + dst.to_string()
    XorlImm(dst, imm) => "xorl $" + imm.to_string() + ", " + dst.show32()
    XorqImm(dst, imm) => "xorq $" + imm.to_string() + ", " + dst.to_string()
    ImullImm(dst, imm) => "imull $" + imm.to_string() + ", " + dst.show32()
    ImulqImm(dst, imm) => "imulq $" + imm.to_string() + ", " + dst.to_string()
    Shll(r) => "shll %cl, " + r.show32()
    Shlq(r) => "shlq %cl, \{r}"
    Shrl(r) => "shrl %cl, " + r.show32()
    Shrq(r) => "shrq %cl, \{r}"
    Sarl(r) => "sarl %cl, " + r.show32()
    Sarq(r) => "sarq %cl, \{r}"
    ShllImm(r, imm) => "shll $" + imm.to_string() + ", " + r.show32()
    ShlqImm(r, imm) => "shlq $" + imm.to_string() + ", " + r.to_string()
    ShrlImm(r, imm) => "shrl $" + imm.to_string() + ", " + r.show32()
    ShrqImm(r, imm) => "shrq $" + imm.to_string() + ", " + r.to_string()
    SarlImm(r, imm) => "sarl $" + imm.to_string() + ", " + r.show32()
    SarqImm(r, imm) => "sarq $" + imm.to_string() + ", " + r.to_string()
    Cqo => "cqo"
    Cdq => "cdq"
    Idivl(r) => "idivl " + r.show32()
    Idivq(r) => "idivq \{r}"
    Divl(r) => "divl " + r.show32()
    Divq(r) => "divq \{r}"
    Cmpsl(a, b) => "cmpl " + b.show32() + ", " + a.show32()
    Cmpq(a, b) => "cmpq \{b}, \{a}"
    CmpslImm(a, imm) => "cmpl $" + imm.to_string() + ", " + a.show32()
    CmpsqImm(a, imm) => "cmpq $" + imm.to_string() + ", " + a.to_string()
    CmpslMem(a, mem) => "cmpl " + mem.to_string() + ", " + a.show32()
    CmpsqMem(a, mem) => "cmpq \{mem}, \{a}"
    // `setcc` writes only the low byte and requires the byte
    // register spelling (`%dil`, `%r9b`, ...); both icmp and fcmp
    // zero the destination with a 32-bit move first so the byte
    // write produces a clean 0/1.
    Sete(r) => "sete " + r.show8()
    Setne(r) => "setne " + r.show8()
    Setg(r) => "setg " + r.show8()
    Setge(r) => "setge " + r.show8()
    Setl(r) => "setl " + r.show8()
    Setle(r) => "setle " + r.show8()
    Seta(r) => "seta " + r.show8()
    Setae(r) => "setae " + r.show8()
    Setb(r) => "setb " + r.show8()
    Setbe(r) => "setbe " + r.show8()
    Je(label) => "je \{label}"
    Jne(label) => "jne \{label}"
    Jg(label) => "jg \{label}"
    Jge(label) => "jge \{label}"
    Jl(label) => "jl \{label}"
    Jle(label) => "jle \{label}"
    Ja(label) => "ja \{label}"
    Jae(label) => "jae \{label}"
    Jb(label) => "jb \{label}"
    Jbe(label) => "jbe \{label}"
    Jmp(label) => "jmp \{label}"
    Call(label) => "call \{label}"
    CallReg(r) => "call *\{r}"
    Ret => "ret"
    Push(r) => "pushq \{r}"
    Pop(r) => "popq \{r}"
    Movss(dst, src) => "movss \{src}, \{dst}"
    Movsd(dst, src) => "movsd \{src}, \{dst}"
    MovssMem(dst, mem) => "movss \{mem}, \{dst}"
    MovsdMem(dst, mem) => "movsd \{mem}, \{dst}"
    MovMemss(mem, src) => "movss \{src}, \{mem}"
    MovMemsd(mem, src) => "movsd \{src}, \{mem}"
    Addss(dst, src) => "addss \{src}, \{dst}"
    Addsd(dst, src) => "addsd \{src}, \{dst}"
    Subss(dst, src) => "subss \{src}, \{dst}"
    Subsd(dst, src) => "subsd \{src}, \{dst}"
    Mulss(dst, src) => "mulss \{src}, \{dst}"
    Mulsd(dst, src) => "mulsd \{src}, \{dst}"
    Divss(dst, src) => "divss \{src}, \{dst}"
    Divsd(dst, src) => "divsd \{src}, \{dst}"
    Negss(r) => "negss \{r}"
    Negsd(r) => "negsd \{r}"
    Xorps(dst, src) => "xorps \{src}, \{dst}"
    Xorpd(dst, src) => "xorpd \{src}, \{dst}"
    Ucomiss(a, b) => "ucomiss \{b}, \{a}"
    Ucomisd(a, b) => "ucomisd \{b}, \{a}"
    MovqGprFreg(src, dst) => "movq \{src}, \{dst}"
    MovqFregGpr(src, dst) => "movq \{src}, \{dst}"
    Cvtsi2ss(dst, src) => "cvtsi2ss " + src.show32() + ", " + dst.to_string()
    Cvtsi2sd(dst, src) => "cvtsi2sd " + src.show32() + ", " + dst.to_string()
    Cvtsi2ssq(dst, src) => "cvtsi2ss \{src}, \{dst}"
    Cvtsi2sdq(dst, src) => "cvtsi2sd \{src}, \{dst}"
    Cvttss2si(dst, src) => "cvttss2si " + src.to_string() + ", " + dst.show32()
    Cvttss2siq(dst, src) =>
      "cvttss2si " + src.to_string() + ", " + dst.to_string()
    Cvttsd2si(dst, src) => "cvttsd2si " + src.to_string() + ", " + dst.show32()
    Cvttsd2siq(dst, src) =>
      "cvttsd2si " + src.to_string() + ", " + dst.to_string()
    Cvtss2sd(dst, src) => "cvtss2sd \{src}, \{dst}"
    Cvtsd2ss(dst, src) => "cvtsd2ss \{src}, \{dst}"
    Testq(a, b) => "testq \{b}, \{a}"
    Js(label) => "js \{label}"
    Jns(label) => "jns \{label}"
    Asciz(s) => ".asciz \"\{s}\""
    Byte(b) => ".byte \{b}"
    Half(h) => ".half \{h}"
    // GAS `.word` is 16-bit on x86-64; `Word` carries 32-bit
    // data (Int32 constants, layout table entries).
    Word(w) => ".long \{w}"
    Quad(q) => ".quad \{q}"
    Zero(n) => ".zero \{n}"
    _ => ""
  }
  logger.write_string("    " + s)
}
