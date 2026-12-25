///|
test "conversion errors retain diagnostic messages" {
  let message = try {
    raise MIRToAArch64Error("unsupported operand")
  } catch {
    MIRToAArch64Error(message) => message
  }
  assert_eq(message, "unsupported operand")
}

///|
/// Regression test for commit 17b34c5 (`fix(aarch64): emit
/// 32-bit compares for i32 ICmp`): i32 comparisons must use
/// `cmp w<reg>` (and `cmp w<reg>, #imm`), not `cmp x<reg>`,
/// because the upper 32 bits of a 64-bit register are
/// unspecified for an i32 value. All ten predicates are
/// exercised; the i64 control case must still use `cmp x<reg>`.
test "aarch64 i32 ICmp emits 32-bit compares" {
  let ctx = @IR.Context::new()
  let mod = ctx.addModule("aarch64_icmp32")
  let builder = ctx.createBuilder()
  let i32_t = ctx.getInt32Ty()
  let i64_t = ctx.getInt64Ty()
  let i1_t = ctx.getInt1Ty()
  let fty32 = ctx.getFunctionType(i32_t, [i32_t, i32_t])
  let f = mod.addFunction(fty32, "icmp32")
  let entry = f.addBasicBlock(name="entry")
  builder.setInsertPoint(entry)
  let a = f.getArg(0).unwrap()
  let b = f.getArg(1).unwrap()
  // Each comparison feeds a store so none is dead-code eliminated.
  let slot = builder.createAlloca(i32_t, name="slot")
  let _ = builder.createStore(builder.createICmpEQ(a, b, name="eq"), slot)
  let _ = builder.createStore(builder.createICmpNE(a, b, name="ne"), slot)
  let _ = builder.createStore(builder.createICmpSGT(a, b, name="sgt"), slot)
  let _ = builder.createStore(builder.createICmpSGE(a, b, name="sge"), slot)
  let _ = builder.createStore(builder.createICmpSLT(a, b, name="slt"), slot)
  let _ = builder.createStore(builder.createICmpSLE(a, b, name="sle"), slot)
  let _ = builder.createStore(builder.createICmpUGT(a, b, name="ugt"), slot)
  let _ = builder.createStore(builder.createICmpUGE(a, b, name="uge"), slot)
  let _ = builder.createStore(builder.createICmpULT(a, b, name="ult"), slot)
  let _ = builder.createStore(builder.createICmpULE(a, b, name="ule"), slot)
  let _ = builder.createRet(a)

  let fty64 = ctx.getFunctionType(i64_t, [i64_t, i64_t])
  let g = mod.addFunction(fty64, "icmp64")
  let gentry = g.addBasicBlock(name="entry")
  builder.setInsertPoint(gentry)
  let ga = g.getArg(0).unwrap()
  let gb = g.getArg(1).unwrap()
  let _ = builder.createStore(
    builder.createICmpSGT(ga, gb, name="sgt64"),
    builder.createAlloca(i64_t, name="gslot"),
  )
  let _ = builder.createRet(ga)

  let asm_mod = compile(mod) catch { _ => panic() }
  let text = asm_mod.to_string()
  // Every i32 comparison uses the 32-bit `cmp w<reg>, w<reg>` form.
  let mut w_cmp_count = 0
  for line in text.split("\n") {
    if line.contains("cmp w") {
      w_cmp_count += 1
    }
  }
  assert_eq(w_cmp_count, 10)
  // No i32 comparison may fall back to the 64-bit form.
  let mut x_cmp_count = 0
  for line in text.split("\n") {
    if line.contains("cmp x") {
      x_cmp_count += 1
    }
  }
  assert_eq(x_cmp_count, 1)
}

///|
/// ABI test: a struct-typed parameter arrives by pointer, and
/// the frontend's GC drop of a heap object is a plain extern
/// `moonbit_decref(ptr)` call. Both must survive translation:
/// the struct field load must be offset by the field's
/// layout offset, and the decref call must appear in the
/// assembly.
test "aarch64 struct parameter field load and decref extern call" {
  let ctx = @IR.Context::new()
  let mod = ctx.addModule("aarch64_struct_abi")
  let builder = ctx.createBuilder()
  let i32_t = ctx.getInt32Ty()
  let void_t = ctx.getVoidTy()
  let ptr_t = ctx.getPtrTy()
  let _ = mod.addFunction(
    ctx.getFunctionType(void_t, [ptr_t]),
    "moonbit_decref",
  )
  let pair_t = ctx.getStructType([i32_t, i32_t])
  let fty = ctx.getFunctionType(i32_t, [ptr_t, ptr_t])
  let f = mod.addFunction(fty, "field_and_drop")
  let entry = f.addBasicBlock(name="entry")
  builder.setInsertPoint(entry)
  let pair = f.getArg(0).unwrap()
  let obj = f.getArg(1).unwrap()
  let second = builder.createGEP(
    pair,
    (pair_t : &@IR.Type),
    [ctx.getConstInt32(0), ctx.getConstInt32(1)],
    name="second_ptr",
  )
  let v = builder.createLoad(i32_t, second, name="second")
  let _ = builder.createCall(mod.getFunction("moonbit_decref").unwrap(), [obj])
  let _ = builder.createRet(v)

  let asm_mod = compile(mod) catch { _ => panic() }
  let text = asm_mod.to_string()
  assert_true(text.contains("bl _moonbit_decref"))
  // The second i32 field sits at byte offset 4 from the pair.
  assert_true(text.contains("add x0, x0, #4"))
  assert_true(text.contains("ldr w2, [x0]"))
}
