# Erdős Problem 210: Kelly-Moser `3n/7` Bound, Divergence, Linear Growth, and `f(7) = 3` in Lean 4

Complete, zero-`sorry` Lean 4 formalization of the Kelly-Moser (1958) ordinary-line theorem, sharp seven-point witness, and linear growth asymptotics for [Erdős Problem 210](https://www.erdosproblems.com/210), structured for mechanical verification with [`comparator`](https://github.com/leanprover/comparator) and submission to the [Palomar formalization registry](https://submit.palomar-registry.org/).

## Formalized Statements

`Challenge.lean` reproduces the Euclidean plane notation `ℝ²`, `EuclideanGeometry.ordinaryLines`, the extremal function `Erdos210.f`, and all four Kelly-Moser / linear-growth theorem declarations verbatim from [`FormalConjectures/ErdosProblems/210.lean`](https://github.com/google-deepmind/formal-conjectures/blob/4cd9f908559b43f5c381bd90efdee87d94377ad2/FormalConjectures/ErdosProblems/210.lean) in `google-deepmind/formal-conjectures`:

- `Erdos210.erdos_210.parts.i`: `Tendsto f atTop atTop` (Motzkin 1951).
- `Erdos210.erdos_210.lower_bound`: `∀ n : ℕ, 3 ≤ n → 3 * n ≤ 7 * f n` (Kelly-Moser 1958, Theorem 3.1).
- `Erdos210.erdos_210.variants.seven`: `f 7 = 3` (Kelly-Moser 1958, combining `3 * 7 ≤ 7 * f 7` with the seven-point configuration).
- `Erdos210.erdos_210.parts.ii`: `(fun n : ℕ => (f n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ))` (Kelly-Moser lower bound combined with the near-pencil upper bound `f(n) ≤ n`).

Every declaration in `Solution.lean` compiles with zero `sorry` and depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Proof Architecture (Zero Euler Formula, Zero Topology, Zero Trigonometry)

Rather than formalizing planar cell complexes or Euler's polyhedral formula, the proof adapts Stefan Felsner's projective-duality attachment argument (*Geometric Graphs and Arrangements*, Section 5.2, Lemmas 5.6-5.8 and Theorem 5.9) directly into pure three-dimensional linear algebra over `Vec3`:

1. **Degenerate Pencil Dichotomy & Near-Pencil Upper Bound (`Erdos210/DegenerateLines.lean`)**:
   Handles point sets covered by two lines through a point `p` (yielding at least `n - 1` ordinary lines, well above `3n/7`), proves the pencil dichotomy (`≤ 2` vs. `≥ 3` lines through every point), and constructs the explicit near-pencil configuration establishing `f(n) ≤ n` for `n ≥ 3`.
2. **Homogeneous Lifts, Attachment Double-Counting & Barycentric Descent (`Erdos210/KellyMoserCore.lean`, `Erdos210/ConeGlue.lean`, `Erdos210/ConeBasis.lean`, `Erdos210/ConeSideFree.lean`)**:
   Embeds `ℝ²` into `ℝ³` via `lift3(x, y) = (x, y, 1)`, represents lines via 3D cross products `cross3`, proves that each ordinary line is attached to at most `4` points (`card_attached_le_four`, used through `line_attached_le_four`): for a fixed order of the two endpoints, attachments split into four sign quadrants `(sp, sq) ∈ Bool × Bool`, and `unique_quadrant_attached` shows that each quadrant holds at most one point, using the oriented ray inequalities (`coneRayP`, `coneRayQ`) and a three-dimensional determinant identity for `cross3`/`dot3`, and establishes three-clause barycentric height descent inside simplicial cones `InConeSharp α β γ`.
3. **Simplicial Cone Minimization & Generic Affine Chart `Π_W` (`Erdos210/ConeLemma56.lean`, `Erdos210/ChartW.lean`)**:
   Proves Felsner Lemma 5.6 (`lemma_5_6_cone`) by minimizing `baryHeight` in a half-closed simplicial cone, and selects a generic normalizing hyperplane `W = (1, t₁, t₂)` avoiding all finitely many intersection vectors `cross3 (lift3 a) (lift3 b)` (`exists_generic_W`) so dual vertices normalize cleanly into `Π_W = { dot3 W x = 1 }` with zero parallel-line degeneracies.
4. **Row Guarantees, Double-Counting Closure & Sharpness at `n = 7` (`Erdos210/Lemma57.lean`, `Erdos210/MainGlue.lean`)**:
   Proves Felsner Lemma 5.7 (`0` incident ordinary lines at `p` imply `≥ 3` attached ordinary lines via `L₀` and two opposite cones) and Felsner Lemma 5.8 (`1` incident ordinary line at `p` implies `≥ 2` attached ordinary lines across adjacent or opposite cones), giving row weight `3 * inc(p) + 2 * att(p) ≥ 6` for every `p ∈ s` and hence `6n ≤ 14|Ord(s)|`, i.e., `3n ≤ 7|Ord(s)|`. Specializing `3 * n ≤ 7 * f n` to `n = 7` yields `3 ≤ f 7`, which combines with Kelly-Moser's seven-point configuration `(0,0), (6,0), (0,6), (3,0), (0,3), (3,3), (2,2)` (`f 7 ≤ 3`) to prove `f 7 = 3`.

## Repository Layout

- `Challenge.lean`: Unmodified target definitions and `sorry`-stubbed theorem statements from `formal-conjectures`.
- `Solution.lean`: Exports all four proved theorems matching `Challenge.lean`.
- `Erdos210/`: Modular proof library (`Defs.lean`, `DegenerateLines.lean`, `KellyMoserCore.lean`, `ConeGlue.lean`, `ConeBasis.lean`, `ConeSideFree.lean`, `ConeLemma56.lean`, `ChartW.lean`, `Lemma57.lean`, `MainGlue.lean`).
- `comparator.json`: Configuration checking `Solution` against `Challenge` across `Lean`, `NanoDa`, and `con-ron`.
- `formalization.yaml`: Schema-validated (`v0.4`) Palomar metadata manifest.

## Verification

```bash
lake build
bash scripts/verify-comparator.sh
python3 scripts/check-lean-sources.py
```

## Related Formalizations

- [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`builds-on`): Upstream source of `EuclideanGeometry.ordinaryLines`, `Erdos210.f`, and the four target statements in `FormalConjectures/ErdosProblems/210.lean`.
- [`plby/lean-proofs`](https://github.com/plby/lean-proofs) (`independent`): Proves a weaker `n / 10` closest-line lower bound against custom `Point` and `ordinaryMinimum` definitions (no open-source license), without formalizing Kelly-Moser's `3n/7` theorem. Zero code was copied from `plby/lean-proofs`.
- [`alpalbayrak91-boop/erdos210-seven-palomar`](https://github.com/alpalbayrak91-boop/erdos210-seven-palomar) ([`PALOMAR-2026-12-05-000042`](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-05-000042&version=1), `supersedes`): Earlier entry by the same author proving `f 7 = 3` via finite case analysis; superseded here by deriving `f 7 = 3` directly from the general Kelly-Moser `3n/7` lower bound.

## License

Released under the Apache-2.0 License (see `LICENSE`).
