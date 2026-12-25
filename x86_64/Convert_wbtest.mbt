///|
/// End-to-end smoke test for the x86_64 backend: build a
/// MoonLLVM module exercising add, mul, sdiv, srem, alloca,
/// a conditional branch and a call with eight i32 parameters
/// (the 7th and 8th land on the caller's stack), compile it,
/// and print the assembly for assembly/run verification.
///
/// Run with `moon test x86_64` and capture the `println`
/// output; then assemble with `x86_64-linux-gnu-gcc`.
test "x86_64 smoke: add/mul/div/rem/alloca/branch/call" {
  let ctx = @IR.Context::new()
  let mod = ctx.addModule("x86_64_smoke")
  let builder = ctx.createBuilder()
  let i32_t = ctx.getInt32Ty()
  let fty = ctx.getFunctionType(i32_t, [i32_t, i32_t])
  let add_f = mod.addFunction(fty, "add")
  let bb = add_f.addBasicBlock(name="entry")
  builder.setInsertPoint(bb)
  let a = add_f.getArg(0).unwrap()
  let b = add_f.getArg(1).unwrap()
  let sum = builder.createAdd(a, b, name="sum")
  let _ = builder.createRet(sum)

  let fty8 = ctx.getFunctionType(i32_t, [
    i32_t, i32_t, i32_t, i32_t, i32_t, i32_t, i32_t, i32_t,
  ])
  let f = mod.addFunction(fty8, "smoke")
  let entry = f.addBasicBlock(name="entry")
  let then_bb = f.addBasicBlock(name="then_bb")
  let else_bb = f.addBasicBlock(name="else_bb")
  let join_bb = f.addBasicBlock(name="join_bb")
  builder.setInsertPoint(entry)
  let p0 = f.getArg(0).unwrap()
  let p1 = f.getArg(1).unwrap()
  let p2 = f.getArg(2).unwrap()
  let p3 = f.getArg(3).unwrap()
  let p4 = f.getArg(4).unwrap()
  let p5 = f.getArg(5).unwrap()
  let p6 = f.getArg(6).unwrap()
  let p7 = f.getArg(7).unwrap()
  let _ = p5
  let _ = p7
  let slot = builder.createAlloca(i32_t, name="slot")
  let _ = builder.createStore(p0, slot)
  let v = builder.createLoad(i32_t, slot, name="v")
  let cond = builder.createICmpSGT(v, p1, name="cond")
  let _ = builder.createCondBr(cond, then_bb, else_bb)

  builder.setInsertPoint(then_bb)
  let q = builder.createMul(p2, p3, name="q")
  let _ = builder.createStore(q, slot)
  let _ = builder.createBr(join_bb)

  builder.setInsertPoint(else_bb)
  let r = builder.createSRem(p2, p3, name="r")
  let _ = builder.createStore(r, slot)
  let _ = builder.createBr(join_bb)

  builder.setInsertPoint(join_bb)
  let w = builder.createLoad(i32_t, slot, name="w")
  let d = builder.createSDiv(p4, p6, name="d")
  let c = builder.createCall(add_f, [w, d], name="c")
  let _ = builder.createRet(c)

  let asm_mod = compile(mod) catch { _ => panic() }
  println(asm_mod)
}

///|
/// Regression test for the `dst == rhs` clobber in two-operand
/// integer ops. For a recursive fib-shaped function the
/// allocator puts the second call's return value in the first
/// argument register (rdi) and the final `add r1, r2` is
/// emitted with `dst == rhs == rdi`; copying the left operand
/// into `dst` first used to destroy the right operand, so
/// `fib(n)` computed `2 * fib(n-1)` instead of
/// `fib(n-1) + fib(n-2)`. The generated code must park the
/// right operand in the reserved r11 scratch before the copy.
test "x86_64 fib add with dst == rhs parks rhs in r11" {
  let ctx = @IR.Context::new()
  let mod = ctx.addModule("fib_dbg")
  let builder = ctx.createBuilder()
  let i32_t = ctx.getInt32Ty()
  let fty = ctx.getFunctionType(i32_t, [i32_t])
  let f = mod.addFunction(fty, "fib")
  let entry = f.addBasicBlock(name="entry")
  let then_bb = f.addBasicBlock(name="then_bb")
  let else_bb = f.addBasicBlock(name="else_bb")
  builder.setInsertPoint(entry)
  let n = f.getArg(0).unwrap()
  let one = ctx.getConstInt32(1)
  let cond = builder.createICmpSLE(n, one, name="cond")
  let _ = builder.createCondBr(cond, then_bb, else_bb)
  builder.setInsertPoint(then_bb)
  let _ = builder.createRet(n)
  builder.setInsertPoint(else_bb)
  let nm1 = builder.createSub(n, one, name="nm1")
  let r1 = builder.createCall(f, [nm1], name="r1")
  let two = ctx.getConstInt32(2)
  let nm2 = builder.createSub(n, two, name="nm2")
  let r2 = builder.createCall(f, [nm2], name="r2")
  let s = builder.createAdd(r1, r2, name="sum")
  let _ = builder.createRet(s)

  let asm_mod = compile(mod) catch { _ => panic() }
  let text = asm_mod.to_string()
  // The second call's return lands in %rdi; the add must save
  // it to %r11d before overwriting %edi with the first result.
  assert_true(text.contains("movl %edi, %r11d"))
  assert_true(text.contains("addl %r11d, %edi"))
}

///|
/// Float conversions used by the frontend (see the `%i32_to_f64`,
/// `%i64_to_f64`, `%u64.to_f64`, `%f64_to_i32`, `%f64_to_i64`,
/// `%f64.to_u32`, `%f32`/`%f64` cast paths in `frontend/lower.mbt`)
/// were previously rejected by the x86_64 `cast` handler. They
/// must now emit the SSE conversion instructions, with the
/// unsigned 64-bit source going through the sign-correction
/// sequence (`testq`/`js` + `addsd 2^63`).
test "x86_64 float casts emit SSE conversions" {
  let ctx = @IR.Context::new()
  let mod = ctx.addModule("x86_64_casts")
  let builder = ctx.createBuilder()
  let i32_t = ctx.getInt32Ty()
  let i64_t = ctx.getInt64Ty()
  let f32_t = ctx.getFloatTy()
  let f64_t = ctx.getDoubleTy()
  let fty = ctx.getFunctionType(f64_t, [i32_t, i64_t, f64_t, f32_t])
  let f = mod.addFunction(fty, "casts")
  let entry = f.addBasicBlock(name="entry")
  builder.setInsertPoint(entry)
  let a = f.getArg(0).unwrap()
  let b = f.getArg(1).unwrap()
  let c = f.getArg(2).unwrap()
  let d = f.getArg(3).unwrap()
  // Store every cast result so none is dead-code eliminated.
  let slot64 = builder.createAlloca(f64_t, name="slot64")
  let slot32 = builder.createAlloca(f32_t, name="slot32")
  let slot_i32 = builder.createAlloca(i32_t, name="slot_i32")
  let slot_i64 = builder.createAlloca(i64_t, name="slot_i64")
  // i32 -> f64, i64 -> f64 (signed), u64 -> f64 (unsigned).
  let _ = builder.createStore(
    builder.createSIToFP(a, f64_t, name="si32"),
    slot64,
  )
  let _ = builder.createStore(
    builder.createSIToFP(b, f64_t, name="si64"),
    slot64,
  )
  let _ = builder.createStore(
    builder.createUIToFP(b, f64_t, name="ui64"),
    slot64,
  )
  // f64 -> i32, f64 -> i64, f64 -> u32, f32 -> f64, f64 -> f32.
  let _ = builder.createStore(
    builder.createFPToSI(c, i32_t, name="f64_i32"),
    slot_i32,
  )
  let _ = builder.createStore(
    builder.createFPToSI(c, i64_t, name="f64_i64"),
    slot_i64,
  )
  let _ = builder.createStore(
    builder.createFPToUI(c, i32_t, name="f64_u32"),
    slot_i32,
  )
  let _ = builder.createStore(
    builder.createFPExt(d, f64_t, name="f32_f64"),
    slot64,
  )
  let _ = builder.createStore(
    builder.createFPTrunc(c, f32_t, name="f64_f32"),
    slot32,
  )
  let _ = builder.createRet(c)

  let asm_mod = compile(mod) catch { _ => panic() }
  let text = asm_mod.to_string()
  // GAS spells the 64-bit-source form `cvtsi2sd %rdi, %xmm0`
  // (no `q` suffix; the width comes from the operand).
  assert_true(text.contains("cvtsi2sd"))
  assert_true(text.contains("cvtsi2sd %r"))
  // Unsigned 64-bit conversion: sign test + correction add.
  assert_true(text.contains("testq"))
  assert_true(text.contains("addsd"))
  // 32- and 64-bit destinations: `cvttsd2si %xmm0, %edi` vs
  // `cvttsd2si %xmm0, %rdi`.
  assert_true(text.contains("cvttsd2si %xmm"))
  assert_true(text.contains("cvttsd2si %xmm") && text.contains(", %r"))
  assert_true(text.contains("cvtss2sd"))
  assert_true(text.contains("cvtsd2ss"))
}

///|
/// ABI/GC-drop test: the frontend emits heap-object
/// destruction as a plain extern `moonbit_decref(ptr)` call
/// (see `Lowerer::emit_decref` in `frontend/lower.mbt`), and
/// 8-argument functions push their 7th/8th arguments on the
/// caller's stack. Both must survive the pipeline: the
/// decref call has to reach the assembly as a `call
/// moonbit_decref`, and the stack arguments must be loaded
/// from above the frame (the `movslq 48(%rsp)` shape the
/// smoke test already pins).
test "x86_64 ABI: decref extern call and 8-arg stack parameters" {
  let ctx = @IR.Context::new()
  let mod = ctx.addModule("x86_64_abi_gc")
  let builder = ctx.createBuilder()
  let i32_t = ctx.getInt32Ty()
  let void_t = ctx.getVoidTy()
  let ptr_t = ctx.getPtrTy()
  let decref_fty = ctx.getFunctionType(void_t, [ptr_t])
  let _ = mod.addFunction(decref_fty, "moonbit_decref")
  let fty8 = ctx.getFunctionType(i32_t, [
    i32_t, i32_t, i32_t, i32_t, i32_t, i32_t, i32_t, i32_t,
  ])
  let f = mod.addFunction(fty8, "drop_then_sum")
  let entry = f.addBasicBlock(name="entry")
  builder.setInsertPoint(entry)
  let p0 = f.getArg(0).unwrap()
  let p6 = f.getArg(6).unwrap()
  let p7 = f.getArg(7).unwrap()
  let slot = builder.createAlloca(i32_t, name="slot")
  let _ = builder.createStore(p0, slot)
  let v = builder.createLoad(i32_t, slot, name="v")
  // Drop the heap object (extern, void-returning runtime
  // call): the decref takes the heap pointer, which the
  // frontend passes as a `ptr` argument of its own.
  let _ = builder.createCall(mod.getFunction("moonbit_decref").unwrap(), [
    builder.createAlloca(i32_t, name="obj"),
  ])
  let s = builder.createAdd(v, builder.createAdd(p6, p7, name="stack_sum"))
  let _ = builder.createRet(s)

  let asm_mod = compile(mod) catch { _ => panic() }
  let text = asm_mod.to_string()
  assert_true(text.contains("call moonbit_decref"))
  // Stack arguments (7th/8th) are loaded from offsets above
  // the frame (56 bytes here), past the return address and
  // the frame size.
  assert_true(text.contains("movslq 64(%rsp)"))
  assert_true(text.contains("movslq 72(%rsp)"))
}

///|
/// White-box check of the `UIToFP(64, 64)` correction sequence:
/// a value >= 2^63 must get `2^63` added back, while the fast
/// path keeps the plain `cvtsi2sd` conversion. This is the
/// shape the `64, 64` arm of `cast` emits.
test "x86_64 UIToFP(64, 64) corrects values >= 2^63" {
  // `cast` maps physical registers, so build the instruction
  // with argument registers directly (no allocation round).
  let mod = @MoonMIR.Module::new(@MoonMIR.ArchConfig::x86_64())
  let func = mod.add_function("uitofp64", [], false)
  let entry = func.append_basic_block("entry")
  let inst = @MoonMIR.Instruction::new(
    @MoonMIR.Cast(@MoonMIR.UIToFP(64, 64)),
    [@MoonMIR.Operand::FRegister(@MoonMIR.FAReg(0))],
    [@MoonMIR.Operand::IRegister(@MoonMIR.AReg(0))],
    entry,
  )
  entry.push(inst)
  let asm = cast(inst, @MoonMIR.UIToFP(64, 64)) catch { _ => panic() }
  let text = asm.map(a => a.to_string()).join("\n")
  assert_true(text.contains("testq"))
  assert_true(text.contains("cvtsi2sd"))
  assert_true(text.contains("addsd"))
  assert_true(text.contains("js"))
  assert_true(text.contains("jns") || text.contains("jmp"))
}

///|
/// White-box check of the `UIToFP(64, 32)` correction: the
/// constant materialized for the >= 2^63 branch must be the
/// float bit pattern of 2^63 (`0x5F000000`), not 2^31
/// (`0x4F000000`), and the correction must be an `addss`
/// (float), not `addsd`.
test "x86_64 UIToFP(64, 32) uses the 2^63 float constant" {
  let mod = @MoonMIR.Module::new(@MoonMIR.ArchConfig::x86_64())
  let func = mod.add_function("uitofp64f32", [], false)
  let entry = func.append_basic_block("entry")
  let inst = @MoonMIR.Instruction::new(
    @MoonMIR.Cast(@MoonMIR.UIToFP(64, 32)),
    [@MoonMIR.Operand::FRegister(@MoonMIR.FAReg(0))],
    [@MoonMIR.Operand::IRegister(@MoonMIR.AReg(0))],
    entry,
  )
  entry.push(inst)
  let asm = cast(inst, @MoonMIR.UIToFP(64, 32)) catch { _ => panic() }
  let mut found_mask = false
  for a in asm {
    match a {
      MovqImm(_, imm) => {
        assert_eq(imm, 0x5F000000L)
        found_mask = true
      }
      _ => ()
    }
  }
  assert_true(found_mask)
  let text = asm.map(a => a.to_string()).join("\n")
  assert_true(text.contains("cvtsi2ss"))
  assert_true(text.contains("addss"))
  assert_true(!text.contains("addsd"))
}
