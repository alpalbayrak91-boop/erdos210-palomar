/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos210.Defs
import Erdos210.MainGlue

@[expose] public section

namespace Erdos210

open EuclideanGeometry Filter Asymptotics

theorem erdos_210.parts.i : Tendsto f atTop atTop :=
  parts_i_proof

theorem erdos_210.lower_bound : ∀ n : ℕ, 3 ≤ n → 3 * n ≤ 7 * f n :=
  lower_bound_proof

theorem erdos_210.variants.seven : f 7 = 3 :=
  variants_seven_proof

theorem erdos_210.parts.ii :
    (fun n : ℕ => (f n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)) :=
  parts_ii_proof

end Erdos210
