///|
test "preferred colors avoid the fallback for integer and floating registers" {
  let graph = InterferenceGraph::new(ArchConfig::debug(), 0)
  let int_node = IRegister(VReg(0))
  let fp_node = FRegister(VFReg(0))
  graph..add_node(int_node).add_node(fp_node)
  let int_colors : Deque[Operand] = Deque([IRegister(AReg(3))])
  let fp_colors : Deque[Operand] = Deque([FRegister(FAReg(3))])
  let preferences : Map[Operand, Deque[Operand]] = Map([
    (int_node, int_colors),
    (fp_node, fp_colors),
  ])
  let (colors, spills) = graph.coloring(preferences)
  assert_true(colors[int_node] == IRegister(AReg(3)))
  assert_true(colors[fp_node] == FRegister(FAReg(3)))
  assert_eq(spills, 0)
}

///|
test "missing preferred colors fall back to an available register" {
  let graph = InterferenceGraph::new(ArchConfig::debug(), 0)
  let int_node = IRegister(VReg(0))
  let fp_node = FRegister(VFReg(0))
  graph..add_node(int_node).add_node(fp_node)
  graph.available_int_colors.clear()
  graph.available_int_colors.add(IRegister(AReg(0)))
  graph.available_fp_colors.clear()
  graph.available_fp_colors.add(FRegister(FAReg(0)))
  let (colors, spills) = graph.coloring(Map([]))
  assert_true(colors[int_node] == IRegister(AReg(0)))
  assert_true(colors[fp_node] == FRegister(FAReg(0)))
  assert_eq(spills, 0)
}

///|

///|
/// Regression test for missing def x live_out interference edges.
///
/// The definition of `v3` is the last instruction of `mid`. Its
/// `live_out` is `{v1, v2, v3}` (the union of the successors' `live_in`),
/// but no instruction's `live_in` contains both `v3` and `v1`: `mid`'s
/// own instructions see `v1`/`v2` before `v3` is defined, `then` uses
/// `v1`/`v2` only, and `else` uses `v3`/`v2` only. Pairwise `live_in`
/// edges therefore never connect `v3` to `v1`, even though the two are
/// simultaneously live from the definition of `v3` until `mid` exits.
/// Without def x live_out edges, coloring can assign `v3` the same
/// register as `v1` and silently clobber it.
///
/// Note the leading `v0 = add v1, v2` in `mid`: without a register use
/// the block takes the `use_any_register` shortcut in `live_analysis`
/// and instruction-level `live_in`/`live_out` are never computed.
test "def interferes with live_out values absent from live_in" {
  let mod = Module::new(ArchConfig::debug())
  let func = mod.add_function("def_liveout", [], false)
  let entry = func.append_basic_block("entry")
  let mid = func.append_basic_block("mid")
  let then_bb = func.append_basic_block("then")
  let else_bb = func.append_basic_block("else")
  entry.succs.push(mid)
  mid.preds.push(entry)
  mid.succs.push(then_bb)
  mid.succs.push(else_bb)
  then_bb.preds.push(mid)
  else_bb.preds.push(mid)
  func.terminal_blocks.push(then_bb)
  func.terminal_blocks.push(else_bb)

  let v0 = func.new_virtual_reg()
  let v1 = func.new_virtual_reg()
  let v2 = func.new_virtual_reg()
  let v3 = func.new_virtual_reg()
  let v4 = func.new_virtual_reg()
  let v5 = func.new_virtual_reg()
  fn ireg(r : IRegister) -> Operand {
    Operand::IRegister(r)
  }
  entry.push(Instruction::new(IMove(32), [ireg(v1)], [Operand::Imm(1L)], entry))
  entry.push(Instruction::new(IMove(32), [ireg(v2)], [Operand::Imm(2L)], entry))
  entry.push(
    Instruction::new(Branch(Jmp, 64), [], [Operand::Label("mid")], entry),
  )
  mid.push(
    Instruction::new(IBinary(Add, 32), [ireg(v0)], [ireg(v1), ireg(v2)], mid),
  )
  mid.push(Instruction::new(IMove(32), [ireg(v3)], [Operand::Imm(3L)], mid))
  then_bb.push(
    Instruction::new(
      IBinary(Add, 32),
      [ireg(v4)],
      [ireg(v1), ireg(v2)],
      then_bb,
    ),
  )
  then_bb.push(Instruction::new(Ret, [], [], then_bb))
  else_bb.push(
    Instruction::new(
      IBinary(Add, 32),
      [ireg(v5)],
      [ireg(v3), ireg(v2)],
      else_bb,
    ),
  )
  else_bb.push(Instruction::new(Ret, [], [], else_bb))

  func.live_analysis()
  let graph = func.build_interference_graph()

  // The missing def x live_out edge: without the fix, `v3` only
  // interferes with `v2` (via the `else` block's live_in).
  assert_true(graph.edges[ireg(v3)].contains(ireg(v1)))
  assert_true(graph.edges[ireg(v3)].contains(ireg(v2)))

  // With two available physical registers, the def x live_out edge must
  // keep `v3` on a different register than `v1`; without it, `v1` and
  // `v3` are non-adjacent and always receive the same first color.
  graph.available_int_colors.clear()
  graph.available_int_colors.add(IRegister(AReg(0)))
  graph.available_int_colors.add(IRegister(AReg(1)))
  let (colors, _) = graph.coloring(Map([]))
  assert_true(colors[ireg(v3)] != colors[ireg(v1)])
  assert_true(colors[ireg(v3)] != colors[ireg(v2)])
}

///|
test "previous-round spill slots are never reused as free colors" {
  // After a rewrite, earlier spills remain as fixed
  // `Mem(FramePtrPrim, offset)` operands that may still be live.
  // Seeding those slots as available colors lets a later-round
  // temporary take the same slot and clobber the live value.
  // Spills must always start at `spilled_count`, never at 0.
  let graph = InterferenceGraph::new(ArchConfig::debug(), 1)
  let int_node = IRegister(VReg(0))
  let other = IRegister(VReg(1))
  graph.available_int_colors.clear()
  graph.add_edge(int_node, other)
  let (colors, spills) = graph.coloring(Map([]))
  assert_true(colors[int_node] == Mem(FramePtrPrim, 8L))
  assert_true(colors[other] == Mem(FramePtrPrim, 16L))
  assert_eq(spills, 3)
}

///|
/// Regression test for the 500-iteration coloring ICE: the old
/// loop panicked once `exit_guard > 500`, even though every
/// iteration colors one node. A function with more than 500
/// virtual registers therefore ICE'd despite making progress.
/// The loop is now bounded by the node count, so 600
/// independent nodes must all be colored (and 600 independent
/// float nodes likewise) without panicking.
test "coloring handles more than 500 uncolored nodes" {
  let graph = InterferenceGraph::new(ArchConfig::debug(), 0)
  let int_nodes : Array[Operand] = []
  for i in 0..<600 {
    let node = IRegister(VReg(i))
    int_nodes.push(node)
    graph.add_node(node)
  }
  let fp_nodes : Array[Operand] = []
  for i in 0..<600 {
    let node = FRegister(VFReg(i))
    fp_nodes.push(node)
    graph.add_node(node)
  }
  let (colors, _) = graph.coloring(Map([]))
  for node in int_nodes {
    assert_true(colors.contains(node))
  }
  for node in fp_nodes {
    assert_true(colors.contains(node))
  }
}

///|
/// High-pressure coloring: 600 pairwise-interfering integer
/// virtual registers with only one available color must not
/// panic and must spill all but one node into distinct fresh
/// slots (starting at offset 0, advancing by 8 bytes).
test "high-pressure interference spills all but one node" {
  let graph = InterferenceGraph::new(ArchConfig::debug(), 0)
  graph.available_int_colors.clear()
  graph.available_int_colors.add(IRegister(AReg(0)))
  let nodes : Array[Operand] = []
  for i in 0..<600 {
    let node = IRegister(VReg(i))
    nodes.push(node)
    graph.add_node(node)
  }
  for i in 0..<600 {
    for j in (i + 1)..<600 {
      graph.add_edge(nodes[i], nodes[j])
    }
  }
  let (colors, spills) = graph.coloring(Map([]))
  assert_eq(spills, 599)
  let mut register_count = 0
  let mut spill_slots : Set[Int64] = Set::new()
  for node in nodes {
    match colors[node] {
      IRegister(_) => register_count += 1
      Mem(FramePtrPrim, offset) => {
        assert_true(!spill_slots.contains(offset))
        spill_slots.add(offset)
      }
      _ => panic()
    }
  }
  assert_eq(register_count, 1)
  assert_eq(spill_slots.length(), 599)
}

///|
test "interfering physical registers force distinct spill slots" {
  let graph = InterferenceGraph::new(ArchConfig::debug(), 0)
  let int_node = IRegister(VReg(0))
  let fp_node = FRegister(VFReg(0))
  graph.available_int_colors.clear()
  graph.available_int_colors.add(IRegister(AReg(0)))
  graph.available_fp_colors.clear()
  graph.available_fp_colors.add(FRegister(FAReg(0)))
  graph.add_edge(int_node, IRegister(AReg(0)))
  graph.add_edge(fp_node, FRegister(FAReg(0)))
  let (colors, spills) = graph.coloring(Map([]))
  assert_true(colors[int_node] == Mem(FramePtrPrim, 0L))
  assert_true(colors[fp_node] == Mem(FramePtrPrim, 8L))
  assert_eq(spills, 2)
}
