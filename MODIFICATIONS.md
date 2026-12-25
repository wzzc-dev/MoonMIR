# Modifications to upstream MoonMIR

This repository is a fork of **moonbitlang/MoonMIR**
(<https://github.com/moonbitlang/MoonMIR>), published as
wzzc-dev/MoonMIR. It is licensed under the Apache License, Version 2.0
(see LICENSE). This file is the modification notice required by
Apache License §4(b) for a distributed modified version of a work.

Measured 2026-12-25 against `upstream/master` at `ca528b4`
(2026-10-29):

- Fork HEAD: `d830cd2` (2026-12-24)
- Commits ahead of `upstream/master`: 11
- Diff: 29 files changed, 3469 insertions(+), 309 deletions(-)
  (`git diff --shortstat upstream/master..HEAD`)

## What changed

1. Current-toolchain compatibility (2026-12-22, first 5 commits):
   explicit `moonbitlang/core/deque` import in `moon.pkg`; explicit
   `@IR.Value::method(...)` calls instead of promoted trait-object
   dot-calls; `ignore(...)` for cascade results. One upstream PR is
   open for this class of change: #6 ("fix: restore current-toolchain
   compatibility and fix aarch64 ELF loadaddr").
2. Interference-graph correctness: `167a604` adds def × live_out
   edges to the interference graph (upstream PR #7, OPEN).
3. aarch64 i32 compare width: `17b34c5` emits 32-bit compares for i32
   `ICmp` (upstream PR #8, OPEN).
4. New **x86_64 backend** (issue #430 in the parent workspace):
   `x86_64/Convert.mbt` (1470 lines), `x86_64/X86Asm.mbt` (497 lines),
   `x86_64/extends.mbt`, `x86_64/Compile.mbt`, `x86_64/moon.pkg` and
   `x86_64/Convert_wbtest.mbt`, plus `ArchConfig.mbt` changes.
   This is a new backend, not a modification of upstream code; it
   follows the existing aarch64/riscv64 backend structure.
5. Register-allocation convergence: `d830cd2` (2026-12-24) — spilled-
   address reloads, frame alignment, and `legalize.mbt` fixes
   (400 lines changed), including `legalize_wbtest.mbt`.

## Upstream PR status (verified 2026-12-25 with `gh pr list`)

Open PRs against moonbitlang/MoonMIR: #3, #6, #7, #8 (all OPEN).
