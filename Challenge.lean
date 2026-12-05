/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic

@[expose] public section

/-!
# Erdős Problem 210: Kelly-Moser `3n/7` Bound, Divergence, Linear Growth, and `f(7) = 3`

Let `f(n)` be the least number of ordinary lines (lines through exactly two points) over all
sets of `n` points in the Euclidean plane `ℝ²`, not all on a line
([erdosproblems.com/210](https://www.erdosproblems.com/210)).

The notation `ℝ²` and the definition `EuclideanGeometry.ordinaryLines` are copied verbatim from
`FormalConjecturesForMathlib/Geometry/2d.lean` and
`FormalConjecturesForMathlib/Geometry/OrdinaryLines.lean`; the definition `Erdos210.f` and the
four theorem statements are copied verbatim from `FormalConjectures/ErdosProblems/210.lean` in
`google-deepmind/formal-conjectures`.

*References:*
- [Mo51] Motzkin, T. S., *The lines and planes connecting the points of a finite set*.
  Transactions of the American Mathematical Society 70 (1951), 451-464.
- [KeMo58] Kelly, L. M. and Moser, W. O. J., *On the number of ordinary lines determined by
  n points*. Canadian Journal of Mathematics 10 (1958), 210-219.
-/

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

namespace EuclideanGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The distinct ordinary lines of a finite point set. The image removes duplicate lines. -/
noncomputable def ordinaryLines (s : Finset V) : Finset (AffineSubspace ℝ V) := by
  classical
  exact (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image
    fun p => line[ℝ, p.1, p.2]).filter fun L => (s.filter fun p => p ∈ L).card = 2

end EuclideanGeometry

namespace Erdos210

open EuclideanGeometry Filter Asymptotics

/-- The sharp ordinary-line guarantee for noncollinear sets of `n` points.
For `n < 3`, there are no such configurations, and the infimum is `0`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ s : Finset ℝ²,
    s.card = n ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧ (ordinaryLines s).card = m}

/-- Motzkin [Mo51] proved that `f(n) -> infinity` as `n -> infinity`.
Verbatim `Erdos210.erdos_210.parts.i` from `FormalConjectures/ErdosProblems/210.lean`. -/
theorem erdos_210.parts.i : Tendsto f atTop atTop := by
  sorry

/-- Kelly and Moser [KeMo58] proved that `f(n) >= 3n/7` for all `n >= 3`.
Verbatim `Erdos210.erdos_210.lower_bound` from `FormalConjectures/ErdosProblems/210.lean`. -/
theorem erdos_210.lower_bound : ∀ n : ℕ, 3 ≤ n → 3 * n ≤ 7 * f n := by
  sorry

/-- Kelly and Moser [KeMo58] give a seven-point configuration with three ordinary
lines, attaining their lower bound at `n = 7`.
Verbatim `Erdos210.erdos_210.variants.seven` from `FormalConjectures/ErdosProblems/210.lean`. -/
theorem erdos_210.variants.seven : f 7 = 3 := by
  sorry

/-- Kelly-Moser [KeMo58] and the near-pencil construction show that `f(n) = Theta(n)`.
Verbatim `Erdos210.erdos_210.parts.ii` from `FormalConjectures/ErdosProblems/210.lean`. -/
theorem erdos_210.parts.ii :
    (fun n : ℕ => (f n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)) := by
  sorry

end Erdos210
