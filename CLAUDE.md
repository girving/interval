# interval

Conservative interval arithmetic in Lean 4 on a software floating point type. README.md has the
overview.

## Building

- Build with `stamp build` (the `Interval` library) or `stamp build +Interval.Interval.Exp` (one
  module and its imports). Do not install elan or run `lake` directly.
- Mathlib comes prebuilt from stamp's store, so the pins must match a stored bundle: Lean
  `v4.35.0`, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. Change them only as a change of
  their own.
- `stamp deps fetch` prints where each dependency's source tree lives; grep Mathlib there.
- Do not pipe `stamp build` into a command that exits early (`head`, `awk '{exit}'`): the build
  hangs. Write the output to a file and filter that.
- Library files are Lean modules (`module`, `public import`, `@[expose] public section`). The files
  under `test/` are not, so stamp cannot build `IntervalTest`; GitHub CI builds it with Lake.

## Layout

- `Interval/Approx`: the `Approx A R` typeclass (`approx x x'`: `x` conservatively approximates
  `x'`) and one class per operation (`ApproxAdd`, `ApproxMul`, `ApproxField`, ...).
- `Interval/Floating`: 64+64 bit software floating point with directed rounding.
- `Interval/Interval`: `Interval` (lower and upper `Floating`) and its arithmetic and special
  functions (`exp`, `log`, `sincos`, powers), each with an `approx` lemma.
- `Interval/Box`: complex boxes. `Interval/EulerMaclaurin`: Euler-Maclaurin with remainder bounds.
- `Interval/Tactic`: the `approx` and `interval` tactics.
- `Interval/Misc`: small extensions of core and Mathlib.

## Conventions

- Lean's `Float` is untrusted and never used in proofs; everything rests on `Floating`.
- `nan` is a value of every approximate type and approximates everything, so operations return
  `nan` instead of taking side conditions.
- A new operation needs its definition, an `approx` lemma tagged `@[approx]`, and a test in `test/`.
- Follow the existing style: 100 columns, `fun x ↦`, `simp only [...]` in library proofs.
