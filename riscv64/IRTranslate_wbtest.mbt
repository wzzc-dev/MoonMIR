///|
/// Guard tests for the IRTranslate rejection points that the
/// frontend provably never reaches (see the evidence comments
/// at the raise sites). Each test drives the full
/// `compile` pipeline on riscv64 and asserts that the
/// rejection fires instead of silently mis-translating.
///
/// Select: `frontend/lower.mbt` never calls `createSelect`;
/// every conditional value is lowered to a branch + PHI.
test "SelectInst is rejected with a documented guard" {
  let ctx = @IR.Context::new()
  let mod = ctx.addModule("select_guard")
  let builder = ctx.createBuilder()
  let i32_t = ctx.getInt32Ty()
  let fty = ctx.getFunctionType(i32_t, [i32_t, i32_t])
  let f = mod.addFunction(fty, "sel")
  let entry = f.addBasicBlock(name="entry")
  builder.setInsertPoint(entry)
  let a = f.getArg(0).unwrap()
  let b = f.getArg(1).unwrap()
  let cond = builder.createICmpSGT(a, b, name="cond")
  let picked = builder.createSelect(cond, a, b, name="picked")
  let _ = builder.createRet(picked)
  let raised = try {
    let _ = compile(mod)
    false
  } catch {
    _ => true
  }
  assert_true(raised)
}

///|
/// ExtractValue/InsertValue: `frontend/lower.mbt` never calls
/// `createExtractValue`/`createInsertValue`; aggregate values
/// flow through `LoadInst` -> `MemGroup` instead. The
/// translation must reject them, not guess a register layout.
test "ExtractValueInst is rejected with a documented guard" {
  let ctx = @IR.Context::new()
  let mod = ctx.addModule("extract_guard")
  let builder = ctx.createBuilder()
  let i32_t = ctx.getInt32Ty()
  let pair_t = ctx.getStructType([i32_t, i32_t])
  let fty = ctx.getFunctionType(i32_t, [pair_t])
  let f = mod.addFunction(fty, "extract")
  let entry = f.addBasicBlock(name="entry")
  builder.setInsertPoint(entry)
  let agg = f.getArg(0).unwrap()
  let first = builder.createExtractValue(agg, [0], name="first")
  let _ = builder.createRet(first)
  let raised = try {
    let _ = compile(mod)
    false
  } catch {
    _ => true
  }
  assert_true(raised)
}

///|
/// InsertValue is the dual guard: the frontend has no
/// `createInsertValue` call site either.
test "InsertValueInst is rejected with a documented guard" {
  let ctx = @IR.Context::new()
  let mod = ctx.addModule("insert_guard")
  let builder = ctx.createBuilder()
  let i32_t = ctx.getInt32Ty()
  let pair_t = ctx.getStructType([i32_t, i32_t])
  let fty = ctx.getFunctionType(pair_t, [pair_t, i32_t])
  let f = mod.addFunction(fty, "insert")
  let entry = f.addBasicBlock(name="entry")
  builder.setInsertPoint(entry)
  let agg = f.getArg(0).unwrap()
  let v = f.getArg(1).unwrap()
  let updated = builder.createInsertValue(agg, v, [1], name="updated")
  let _ = builder.createRet(updated)
  let raised = try {
    let _ = compile(mod)
    false
  } catch {
    _ => true
  }
  assert_true(raised)
}

///|
/// A `StructType` GEP index past the last field is outside
/// the frontend's emission shape (every `createGEP` call site
/// indexes a real field) and must keep raising instead of
/// reading a bogus offset.
test "GEP with an out-of-bounds struct field index is rejected" {
  let ctx = @IR.Context::new()
  let mod = ctx.addModule("gep_guard")
  let builder = ctx.createBuilder()
  let i32_t = ctx.getInt32Ty()
  let ptr_t = ctx.getPtrTy()
  let struct_t = ctx.getStructType([i32_t, i32_t])
  let fty = ctx.getFunctionType(i32_t, [ptr_t])
  let f = mod.addFunction(fty, "gep_bad")
  let entry = f.addBasicBlock(name="entry")
  builder.setInsertPoint(entry)
  let ptr = f.getArg(0).unwrap()
  let bad = builder.createGEP(
    ptr,
    (struct_t : &@IR.Type),
    [ctx.getConstInt32(0), ctx.getConstInt32(5)],
    name="bad",
  )
  let _ = builder.createStore(
    builder.createLoad(i32_t, bad, name="bad_val"),
    builder.createAlloca(i32_t, name="bad_slot"),
  )
  let _ = builder.createRet(ctx.getConstInt32(0))
  let raised = try {
    let _ = compile(mod)
    false
  } catch {
    _ => true
  }
  assert_true(raised)
}

///|
/// The GEP shape the frontend *does* emit — constant indices
/// through `ArrayType` (`[0 x T]`) and `StructType` pointees —
/// must keep working end to end.
test "frontend-shaped GEP (array and struct, constant indices) compiles" {
  let ctx = @IR.Context::new()
  let mod = ctx.addModule("gep_ok")
  let builder = ctx.createBuilder()
  let i32_t = ctx.getInt32Ty()
  let ptr_t = ctx.getPtrTy()
  let arr_t = ctx.getArrayType(i32_t, 0)
  let struct_t = ctx.getStructType([i32_t, i32_t])
  let fty = ctx.getFunctionType(i32_t, [ptr_t, i32_t])
  let f = mod.addFunction(fty, "gep_ok")
  let entry = f.addBasicBlock(name="entry")
  builder.setInsertPoint(entry)
  let base = f.getArg(0).unwrap()
  let idx = f.getArg(1).unwrap()
  let elem = builder.createGEP(
    base,
    (arr_t : &@IR.Type),
    [ctx.getConstInt32(0), idx],
    name="elem",
  )
  let v = builder.createLoad(i32_t, elem, name="v")
  let header = builder.createGEP(
    base,
    (struct_t : &@IR.Type),
    [ctx.getConstInt32(0), ctx.getConstInt32(1)],
    name="header",
  )
  let _ = builder.createLoad(i32_t, header, name="h")
  let _ = builder.createRet(v)
  let asm_mod = compile(mod) catch { _ => panic() }
  assert_true(asm_mod.to_string().contains("gep_ok"))
}

///|
/// Global-constant translation: the GC/layout tables the
/// frontend emits as module-level constants must land in the
/// assembly as initialized data with the exact widths, not as
/// zero-fill. A constant array of i32s is the shape of a
/// layout offset table.
test "riscv64 global constant array emits initialized data" {
  let ctx = @IR.Context::new()
  let mod = ctx.addModule("riscv64_globals")
  let i32_t = ctx.getInt32Ty()
  let arr_t = ctx.getArrayType(i32_t, 3)
  let _ = mod.addGlobalConstant(
    (arr_t : &@IR.Type),
    "layout_offsets",
    ctx.getConstInt32Array([0, 4, 8]),
  )
  let fty = ctx.getFunctionType(i32_t, [])
  let f = mod.addFunction(fty, "main")
  let entry = f.addBasicBlock(name="entry")
  let builder = ctx.createBuilder()
  builder.setInsertPoint(entry)
  let _ = builder.createRet(ctx.getConstInt32(0))
  let asm_mod = compile(mod) catch { _ => panic() }
  let text = asm_mod.to_string()
  assert_true(text.contains("layout_offsets"))
  assert_true(text.contains(".word 0"))
  assert_true(text.contains(".word 4"))
  assert_true(text.contains(".word 8"))
}
