/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos210.Defs

@[expose] public section

namespace Erdos210

open EuclideanGeometry Filter Asymptotics
open scoped BigOperators

/-! ### 1. Homogeneous 3D Lift, Cross Products & Cramer's Identity -/

/-- Concrete 3-vector with instant definitional projection reduction. -/
@[ext]
structure Vec3 where
  x : ℝ
  y : ℝ
  z : ℝ

/-- Homogeneous lift `(p₀, p₁) ↦ (p₀, p₁, 1) ∈ ℝ³`. -/
def lift3 (p : ℝ²) : Vec3 := ⟨p 0, p 1, 1⟩

/-- Standard dot product on `Vec3`. -/
def dot3 (u v : Vec3) : ℝ := u.x * v.x + u.y * v.y + u.z * v.z

/-- Standard cross product on `Vec3`. -/
def cross3 (u v : Vec3) : Vec3 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

/-- Scalar multiplication on `Vec3`. -/
def smul3 (c : ℝ) (u : Vec3) : Vec3 := ⟨c * u.x, c * u.y, c * u.z⟩

lemma dot3_comm (u v : Vec3) : dot3 u v = dot3 v u := by
  unfold dot3; ring

lemma dot3_cross3_self_left (u v : Vec3) : dot3 u (cross3 u v) = 0 := by
  dsimp [dot3, cross3]; ring

lemma dot3_cross3_self_right (u v : Vec3) : dot3 v (cross3 u v) = 0 := by
  dsimp [dot3, cross3]; ring

lemma dot3_cross3_anticomm (u v w : Vec3) : dot3 u (cross3 v w) = -dot3 w (cross3 v u) := by
  dsimp [dot3, cross3]; ring

/-- **Scalar 3D Cramer Identity:** For any `u, v, w, a, b : Vec3`,
`det(u,v,w) * (b · a) = det(a,v,w)*(b · u) + det(u,a,w)*(b · v) + det(u,v,a)*(b · w)`. -/
theorem cramer3_dot (u v w a b : Vec3) :
    dot3 w (cross3 u v) * dot3 b a =
      dot3 a (cross3 v w) * dot3 b u +
      dot3 a (cross3 w u) * dot3 b v +
      dot3 a (cross3 u v) * dot3 b w := by
  dsimp [dot3, cross3]
  ring

lemma lift3_injective : Function.Injective lift3 := by
  intro p q h
  ext i
  fin_cases i
  · exact congrArg Vec3.x h
  · exact congrArg Vec3.y h

/-- Two lifted points with proportional homogeneous vectors are equal. -/
lemma eq_of_smul_lift3 {p q : ℝ²} {a b : ℝ} (ha : a ≠ 0)
    (hx : a * (lift3 p).x = b * (lift3 q).x)
    (hy : a * (lift3 p).y = b * (lift3 q).y)
    (hz : a * (lift3 p).z = b * (lift3 q).z) : p = q := by
  dsimp [lift3] at hx hy hz
  have hab : a = b := by linarith
  subst hab
  ext i
  fin_cases i
  · exact mul_left_cancel₀ ha hx
  · exact mul_left_cancel₀ ha hy

/-- Distinct points in `ℝ²` have nonzero lifted cross product. -/
lemma cross3_lift3_ne_zero {p q : ℝ²} (hpq : p ≠ q) : cross3 (lift3 p) (lift3 q) ≠ ⟨0, 0, 0⟩ := by
  intro h0
  apply hpq
  have hx := congrArg Vec3.y h0
  have hy := congrArg Vec3.x h0
  dsimp [cross3, lift3] at hx hy
  ext i
  fin_cases i
  · change p 0 = q 0; linarith
  · change p 1 = q 1; linarith

/-- `r ∈ line[ℝ, p, q]` iff `dot3 (lift3 r) (cross3 (lift3 p) (lift3 q)) = 0` (for `p ≠ q`). -/
theorem mem_line_iff_dot3_cross3_eq_zero {p q r : ℝ²} (hpq : p ≠ q) :
    r ∈ line[ℝ, p, q] ↔ dot3 (lift3 r) (cross3 (lift3 p) (lift3 q)) = 0 := by
  constructor
  · intro hr
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hr
    have h0 : t * (q 0 - p 0) + p 0 = r 0 := by
      have := congrArg (fun v : ℝ² => v 0) ht
      simpa [AffineMap.lineMap_apply] using this
    have h1 : t * (q 1 - p 1) + p 1 = r 1 := by
      have := congrArg (fun v : ℝ² => v 1) ht
      simpa [AffineMap.lineMap_apply] using this
    change r 0 * (p 1 * 1 - 1 * q 1) + r 1 * (1 * q 0 - p 0 * 1) + 1 * (p 0 * q 1 - p 1 * q 0) = 0
    rw [← h0, ← h1]
    ring
  · intro hdet
    change r 0 * (p 1 * 1 - 1 * q 1) + r 1 * (1 * q 0 - p 0 * 1) + 1 * (p 0 * q 1 - p 1 * q 0) = 0 at hdet
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    by_cases hx : p 0 = q 0
    · have hy : p 1 ≠ q 1 := by
        intro hy; apply hpq; ext i; fin_cases i
        · exact hx
        · exact hy
      have hsub : q 1 - p 1 ≠ 0 := sub_ne_zero.mpr hy.symm
      refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_⟩
      have hrx : r 0 = q 0 := by
        rw [hx] at hdet
        have hprod : (r 0 - q 0) * (p 1 - q 1) = 0 := by linarith
        rcases mul_eq_zero.mp hprod with hr0 | hp1
        · linarith
        · exfalso; apply hy; linarith
      ext i
      fin_cases i
      · change (r 1 - p 1) / (q 1 - p 1) * (q 0 - p 0) + p 0 = r 0
        rw [hx, hrx]; ring
      · change (r 1 - p 1) / (q 1 - p 1) * (q 1 - p 1) + p 1 = r 1
        field_simp [hsub]; ring
    · have hsub : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
      refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_⟩
      ext i
      fin_cases i
      · change (r 0 - p 0) / (q 0 - p 0) * (q 0 - p 0) + p 0 = r 0
        field_simp [hsub]; ring
      · change (r 0 - p 0) / (q 0 - p 0) * (q 1 - p 1) + p 1 = r 1
        field_simp [hsub]; linarith

/-! ### 2. Exact 3-Ray Cone Attachment & Proof of the Four Attachment Lemma -/

/-- Orient a dual plane normal `u` so that `dot3 u v > 0` (when `dot3 u v ≠ 0`). -/
noncomputable def orientPos (u v : Vec3) : Vec3 :=
  if 0 < dot3 u v then u else smul3 (-1) u

lemma dot3_orientPos_pos {u v : Vec3} (h : dot3 u v ≠ 0) : 0 < dot3 (orientPos u v) v := by
  unfold orientPos
  split_ifs with hpos
  · exact hpos
  · have hlt : dot3 u v < 0 := lt_of_le_of_ne (le_of_not_gt hpos) h
    dsimp [dot3, smul3] at hlt ⊢
    linarith

/-- Sign multiplier `Bool → ℝ`: `true ↦ 1`, `false ↦ -1`. -/
def sgnR (b : Bool) : ℝ := if b then 1 else -1

lemma sgnR_sq (b : Bool) : sgnR b * sgnR b = 1 := by cases b <;> simp [sgnR]
lemma sgnR_ne_zero (b : Bool) : sgnR b ≠ 0 := by cases b <;> simp [sgnR]

/-- Extreme ray `rayP` on `hq = 0, hr = 0` oriented with `dot3 hp rayP > 0`. -/
noncomputable def coneRayP (p q r : ℝ²) (sp sq : Bool) : Vec3 :=
  let v := cross3 (lift3 p) (lift3 q)
  let hq := smul3 (sgnR sq) (lift3 q)
  let hr := orientPos (lift3 r) v
  smul3 (sgnR (sp == sq)) (cross3 hq hr)

/-- Extreme ray `rayQ` on `hp = 0, hr = 0` oriented with `dot3 hq rayQ > 0`. -/
noncomputable def coneRayQ (p q r : ℝ²) (sp sq : Bool) : Vec3 :=
  let v := cross3 (lift3 p) (lift3 q)
  let hp := smul3 (sgnR sp) (lift3 p)
  let hr := orientPos (lift3 r) v
  smul3 (sgnR (sp == sq)) (cross3 hr hp)

/-- `r ∈ s \ {p, q}` is cone-attached to the ordinary pair `(p, q)` in quadrant `(sp, sq)` iff
every `t ∈ s \ {p, q}` has nonnegative oriented inner product on both extreme rays. -/
def IsQuadrantAttached (s : Finset ℝ²) (p q r : ℝ²) (sp sq : Bool) : Prop :=
  r ∈ s ∧ r ≠ p ∧ r ≠ q ∧
    let v := cross3 (lift3 p) (lift3 q)
    ∀ t ∈ s, t ≠ p → t ≠ q →
      0 ≤ dot3 (orientPos (lift3 t) v) (coneRayP p q r sp sq) ∧
      0 ≤ dot3 (orientPos (lift3 t) v) (coneRayQ p q r sp sq)

/-- **Four Attachment Uniqueness Theorem (Kelly–Moser Lemma 1 / Felsner Theorem 5.9):**
For any ordinary pair `(p, q)` of `s` and any fixed quadrant `(sp, sq) ∈ Bool × Bool`,
at most ONE point `r ∈ s` satisfies `IsQuadrantAttached s p q r sp sq`. -/
theorem unique_quadrant_attached {s : Finset ℝ²} {p q r₁ r₂ : ℝ²} (sp sq : Bool)
    (hord : ∀ t ∈ s, t ≠ p → t ≠ q → dot3 (lift3 t) (cross3 (lift3 p) (lift3 q)) ≠ 0)
    (h₁ : IsQuadrantAttached s p q r₁ sp sq)
    (h₂ : IsQuadrantAttached s p q r₂ sp sq) :
    r₁ = r₂ := by
  rcases h₁ with ⟨hr₁s, hr₁p, hr₁q, hatt₁⟩
  rcases h₂ with ⟨hr₂s, hr₂p, hr₂q, hatt₂⟩
  let v := cross3 (lift3 p) (lift3 q)
  let hp := smul3 (sgnR sp) (lift3 p)
  let hq := smul3 (sgnR sq) (lift3 q)
  let u₁ := orientPos (lift3 r₁) v
  let u₂ := orientPos (lift3 r₂) v
  let d₁ := dot3 u₁ v
  let d₂ := dot3 u₂ v
  have hv₁ : 0 < d₁ := dot3_orientPos_pos (hord r₁ hr₁s hr₁p hr₁q)
  have hv₂ : 0 < d₂ := dot3_orientPos_pos (hord r₂ hr₂s hr₂p hr₂q)
  have h12 := hatt₁ r₂ hr₂s hr₂p hr₂q
  have h21 := hatt₂ r₁ hr₁s hr₁p hr₁q
  have hanti_P : dot3 u₂ (coneRayP p q r₁ sp sq) = - dot3 u₁ (coneRayP p q r₂ sp sq) := by
    dsimp [coneRayP, hq, u₁, u₂, v, dot3, cross3, smul3]; ring
  have hanti_Q : dot3 u₂ (coneRayQ p q r₁ sp sq) = - dot3 u₁ (coneRayQ p q r₂ sp sq) := by
    dsimp [coneRayQ, hp, u₁, u₂, v, dot3, cross3, smul3]; ring
  have hzero_P : dot3 u₂ (coneRayP p q r₁ sp sq) = 0 := by linarith [h12.1, h21.1, hanti_P]
  have hzero_Q : dot3 u₂ (coneRayQ p q r₁ sp sq) = 0 := by linarith [h12.2, h21.2, hanti_Q]
  have hcP : dot3 u₂ (cross3 hq u₁) = 0 := by
    have hmul : sgnR (sp == sq) * dot3 u₂ (cross3 hq u₁) = 0 := by
      have heq : dot3 u₂ (coneRayP p q r₁ sp sq) = sgnR (sp == sq) * dot3 u₂ (cross3 hq u₁) := by
        dsimp [coneRayP, hq, u₁, v, dot3, cross3, smul3]; ring
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sgnR_ne_zero _)
  have hcQ : dot3 u₂ (cross3 u₁ hp) = 0 := by
    have hmul : sgnR (sp == sq) * dot3 u₂ (cross3 u₁ hp) = 0 := by
      have heq : dot3 u₂ (coneRayQ p q r₁ sp sq) = sgnR (sp == sq) * dot3 u₂ (cross3 u₁ hp) := by
        dsimp [coneRayQ, hp, u₁, v, dot3, cross3, smul3]; ring
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left (sgnR_ne_zero _)
  have hsgn_ne : sgnR sp * sgnR sq ≠ 0 := mul_ne_zero (sgnR_ne_zero sp) (sgnR_ne_zero sq)
  have hd1 : dot3 u₁ (cross3 hp hq) = (sgnR sp * sgnR sq) * d₁ := by
    dsimp [d₁, hp, hq, v, dot3, cross3, smul3]; ring
  have hd2 : dot3 u₂ (cross3 hp hq) = (sgnR sp * sgnR sq) * d₂ := by
    dsimp [d₂, hp, hq, v, dot3, cross3, smul3]; ring
  have hprop_x : d₁ * u₂.x = d₂ * u₁.x := by
    have hcr := cramer3_dot hp hq u₁ u₂ ⟨1, 0, 0⟩
    have he2 : dot3 ⟨1, 0, 0⟩ u₂ = u₂.x := by dsimp [dot3]; ring
    have he1 : dot3 ⟨1, 0, 0⟩ u₁ = u₁.x := by dsimp [dot3]; ring
    rw [hcP, hcQ, zero_mul, zero_mul, zero_add, zero_add, hd1, hd2, he2, he1] at hcr
    apply mul_left_cancel₀ hsgn_ne; linear_combination hcr
  have hprop_y : d₁ * u₂.y = d₂ * u₁.y := by
    have hcr := cramer3_dot hp hq u₁ u₂ ⟨0, 1, 0⟩
    have he2 : dot3 ⟨0, 1, 0⟩ u₂ = u₂.y := by dsimp [dot3]; ring
    have he1 : dot3 ⟨0, 1, 0⟩ u₁ = u₁.y := by dsimp [dot3]; ring
    rw [hcP, hcQ, zero_mul, zero_mul, zero_add, zero_add, hd1, hd2, he2, he1] at hcr
    apply mul_left_cancel₀ hsgn_ne; linear_combination hcr
  have hprop_z : d₁ * u₂.z = d₂ * u₁.z := by
    have hcr := cramer3_dot hp hq u₁ u₂ ⟨0, 0, 1⟩
    have he2 : dot3 ⟨0, 0, 1⟩ u₂ = u₂.z := by dsimp [dot3]; ring
    have he1 : dot3 ⟨0, 0, 1⟩ u₁ = u₁.z := by dsimp [dot3]; ring
    rw [hcP, hcQ, zero_mul, zero_mul, zero_add, zero_add, hd1, hd2, he2, he1] at hcr
    apply mul_left_cancel₀ hsgn_ne; linear_combination hcr
  have hu₁_pm : ∃ σ₁ : ℝ, σ₁ ≠ 0 ∧ u₁ = smul3 σ₁ (lift3 r₁) := by
    dsimp [u₁, orientPos]
    split_ifs
    · exact ⟨1, one_ne_zero, by ext <;> simp [smul3]⟩
    · exact ⟨-1, by norm_num, rfl⟩
  have hu₂_pm : ∃ σ₂ : ℝ, σ₂ ≠ 0 ∧ u₂ = smul3 σ₂ (lift3 r₂) := by
    dsimp [u₂, orientPos]
    split_ifs
    · exact ⟨1, one_ne_zero, by ext <;> simp [smul3]⟩
    · exact ⟨-1, by norm_num, rfl⟩
  obtain ⟨σ₁, hσ₁, hu₁_eq⟩ := hu₁_pm
  obtain ⟨σ₂, hσ₂, hu₂_eq⟩ := hu₂_pm
  have hx_smul : (d₂ * σ₁) * (lift3 r₁).x = (d₁ * σ₂) * (lift3 r₂).x := by
    have hux : u₁.x = σ₁ * (lift3 r₁).x := by rw [hu₁_eq]; rfl
    have huy : u₂.x = σ₂ * (lift3 r₂).x := by rw [hu₂_eq]; rfl
    calc (d₂ * σ₁) * (lift3 r₁).x = d₂ * (σ₁ * (lift3 r₁).x) := by ring
      _ = d₂ * u₁.x := by rw [← hux]
      _ = d₁ * u₂.x := hprop_x.symm
      _ = d₁ * (σ₂ * (lift3 r₂).x) := by rw [huy]
      _ = (d₁ * σ₂) * (lift3 r₂).x := by ring
  have hy_smul : (d₂ * σ₁) * (lift3 r₁).y = (d₁ * σ₂) * (lift3 r₂).y := by
    have hux : u₁.y = σ₁ * (lift3 r₁).y := by rw [hu₁_eq]; rfl
    have huy : u₂.y = σ₂ * (lift3 r₂).y := by rw [hu₂_eq]; rfl
    calc (d₂ * σ₁) * (lift3 r₁).y = d₂ * (σ₁ * (lift3 r₁).y) := by ring
      _ = d₂ * u₁.y := by rw [← hux]
      _ = d₁ * u₂.y := hprop_y.symm
      _ = d₁ * (σ₂ * (lift3 r₂).y) := by rw [huy]
      _ = (d₁ * σ₂) * (lift3 r₂).y := by ring
  have hz_smul : (d₂ * σ₁) * (lift3 r₁).z = (d₁ * σ₂) * (lift3 r₂).z := by
    have hux : u₁.z = σ₁ * (lift3 r₁).z := by rw [hu₁_eq]; rfl
    have huy : u₂.z = σ₂ * (lift3 r₂).z := by rw [hu₂_eq]; rfl
    calc (d₂ * σ₁) * (lift3 r₁).z = d₂ * (σ₁ * (lift3 r₁).z) := by ring
      _ = d₂ * u₁.z := by rw [← hux]
      _ = d₁ * u₂.z := hprop_z.symm
      _ = d₁ * (σ₂ * (lift3 r₂).z) := by rw [huy]
      _ = (d₁ * σ₂) * (lift3 r₂).z := by ring
  exact eq_of_smul_lift3 (mul_ne_zero (ne_of_gt hv₂) hσ₁) hx_smul hy_smul hz_smul

/-- Corollary: At most 4 points in `s` are attached to an ordinary pair `(p, q)` across all
four quadrants `(sp, sq) ∈ Bool × Bool`. -/
theorem card_attached_le_four (s : Finset ℝ²) (p q : ℝ²)
    (hord : ∀ t ∈ s, t ≠ p → t ≠ q → dot3 (lift3 t) (cross3 (lift3 p) (lift3 q)) ≠ 0)
    [DecidablePred (fun r : ℝ² => ∃ sp sq : Bool, IsQuadrantAttached s p q r sp sq)] :
    (s.filter (fun r => ∃ sp sq : Bool, IsQuadrantAttached s p q r sp sq)).card ≤ 4 := by
  classical
  let quads : Finset (Bool × Bool) := Finset.univ
  have hcov : s.filter (fun r => ∃ sp sq : Bool, IsQuadrantAttached s p q r sp sq) ⊆
      quads.biUnion (fun qd => s.filter (fun r => IsQuadrantAttached s p q r qd.1 qd.2)) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrs, sp, sq, hatt⟩
    exact Finset.mem_biUnion.mpr ⟨(sp, sq), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hrs, hatt⟩⟩
  calc (s.filter (fun r => ∃ sp sq : Bool, IsQuadrantAttached s p q r sp sq)).card
      ≤ (quads.biUnion (fun qd => s.filter (fun r => IsQuadrantAttached s p q r qd.1 qd.2))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ qd ∈ quads, (s.filter (fun r => IsQuadrantAttached s p q r qd.1 qd.2)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _qd ∈ quads, 1 := by
        refine Finset.sum_le_sum fun qd _ => ?_
        rw [Finset.card_le_one_iff]
        intro r₁ r₂ hr₁ hr₂
        simp only [Finset.mem_filter] at hr₁ hr₂
        exact unique_quadrant_attached qd.1 qd.2 hord hr₁.2 hr₂.2
    _ = 4 := by simp [quads]

/-! ### 3. Barycentric Three Clause Step (Felsner Lemma 5.6 — Zero Distance, Zero Topology) -/

/-- Normalized barycentric height `γ(x) / (α(x) + β(x) + γ(x))` on a 3D cone `{α, β, γ ≥ 0}`. -/
noncomputable def baryHeight (α β γ x : Vec3) : ℝ :=
  dot3 γ x / (dot3 α x + dot3 β x + dot3 γ x)

/-- Linear combination `a • u + b • v` in `Vec3`. -/
def linComb3 (a : ℝ) (u : Vec3) (b : ℝ) (v : Vec3) : Vec3 :=
  ⟨a * u.x + b * v.x, a * u.y + b * v.y, a * u.z + b * v.z⟩

/-- **Barycentric Kelly Descent Lemma (Heart of Felsner Lemma 5.6):**
Let `x` lie strictly inside `{α > 0, β > 0, γ > 0}`, and let `v₁, v₂, v₃` lie on the base segment
`{γ = 0, α ≥ 0, β ≥ 0, α + β > 0}` with `v₂ = (1 - t) • v₁ + t • v₃` (`0 < t < 1`). If a plane
`M` passes through `v₂`, misses `v₁`, and misses `x`, then `M` meets either `(v₁, x)` or `(v₃, x)`
at a point `x'` strictly inside `{γ > 0, α ≥ 0, β ≥ 0}` with strictly smaller `baryHeight`. -/
theorem barycentric_three_clause_descent {α β γ M x v₁ v₂ v₃ : Vec3} {t : ℝ}
    (hαx : 0 ≤ dot3 α x) (hβx : 0 ≤ dot3 β x) (hγx : 0 < dot3 γ x)
    (hα1 : 0 ≤ dot3 α v₁) (hβ1 : 0 ≤ dot3 β v₁) (hγ1 : dot3 γ v₁ = 0) (hab1 : 0 < dot3 α v₁ + dot3 β v₁)
    (hα3 : 0 ≤ dot3 α v₃) (hβ3 : 0 ≤ dot3 β v₃) (hγ3 : dot3 γ v₃ = 0) (hab3 : 0 < dot3 α v₃ + dot3 β v₃)
    (ht0 : 0 < t) (ht1 : t < 1)
    (hv₂ : v₂ = linComb3 (1 - t) v₁ t v₃)
    (hMv₂ : dot3 M v₂ = 0) (hMv₁ : dot3 M v₁ ≠ 0) (hMx : dot3 M x ≠ 0) :
    ∃ x' : Vec3,
      dot3 M x' = 0 ∧
      ((∃ a b : ℝ, 0 < a ∧ 0 < b ∧ x' = linComb3 a v₁ b x) ∨
       (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ x' = linComb3 a v₃ b x)) ∧
      0 ≤ dot3 α x' ∧ 0 ≤ dot3 β x' ∧ 0 < dot3 α x' + dot3 β x' ∧ 0 < dot3 γ x' ∧
      baryHeight α β γ x' < baryHeight α β γ x := by
  have hlin_v₂ : dot3 M v₂ = (1 - t) * dot3 M v₁ + t * dot3 M v₃ := by
    rw [hv₂]; dsimp [dot3, linComb3]; ring
  have hopp_13 : dot3 M v₁ * dot3 M v₃ < 0 := by
    have hrel : t * dot3 M v₃ = -(1 - t) * dot3 M v₁ := by linarith
    have hsq : t * (dot3 M v₁ * dot3 M v₃) = -(1 - t) * (dot3 M v₁) ^ 2 := by
      calc t * (dot3 M v₁ * dot3 M v₃) = dot3 M v₁ * (t * dot3 M v₃) := by ring
        _ = dot3 M v₁ * (-(1 - t) * dot3 M v₁) := by rw [hrel]
        _ = -(1 - t) * (dot3 M v₁) ^ 2 := by ring
    have hpos_sq : 0 < (dot3 M v₁) ^ 2 := sq_pos_of_ne_zero hMv₁
    have hrhs_neg : -(1 - t) * (dot3 M v₁) ^ 2 < 0 := by nlinarith
    nlinarith
  have hchoice : dot3 M v₁ * dot3 M x < 0 ∨ dot3 M v₃ * dot3 M x < 0 := by
    rcases lt_trichotomy (dot3 M x) 0 with hx_neg | hx_zero | hx_pos
    · rcases lt_trichotomy (dot3 M v₁) 0 with h1_neg | h1_zero | h1_pos
      · right; have h3_pos : 0 < dot3 M v₃ := by nlinarith
        nlinarith
      · exact (hMv₁ h1_zero).elim
      · left; nlinarith
    · exact (hMx hx_zero).elim
    · rcases lt_trichotomy (dot3 M v₁) 0 with h1_neg | h1_zero | h1_pos
      · left; nlinarith
      · exact (hMv₁ h1_zero).elim
      · right; have h3_neg : dot3 M v₃ < 0 := by nlinarith
        nlinarith
  have hbuild : ∀ (vk : Vec3),
      0 ≤ dot3 α vk → 0 ≤ dot3 β vk → dot3 γ vk = 0 → 0 < dot3 α vk + dot3 β vk →
      dot3 M vk * dot3 M x < 0 →
      ∃ x' : Vec3, dot3 M x' = 0 ∧
        (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ x' = linComb3 a vk b x) ∧
        0 ≤ dot3 α x' ∧ 0 ≤ dot3 β x' ∧ 0 < dot3 α x' + dot3 β x' ∧ 0 < dot3 γ x' ∧
        baryHeight α β γ x' < baryHeight α β γ x := by
    intro vk hαk hβk hγk habk hprod_neg
    let a := |dot3 M x|
    let b := |dot3 M vk|
    have ha : 0 < a := abs_pos.mpr hMx
    have hMvk_ne : dot3 M vk ≠ 0 := fun h0 => by rw [h0, zero_mul] at hprod_neg; exact lt_irrefl 0 hprod_neg
    have hb : 0 < b := abs_pos.mpr hMvk_ne
    let x' := linComb3 a vk b x
    have hα_lin : dot3 α x' = a * dot3 α vk + b * dot3 α x := by dsimp [dot3, x', linComb3]; ring
    have hβ_lin : dot3 β x' = a * dot3 β vk + b * dot3 β x := by dsimp [dot3, x', linComb3]; ring
    have hγ_lin : dot3 γ x' = b * dot3 γ x := by
      have : dot3 γ x' = a * dot3 γ vk + b * dot3 γ x := by dsimp [dot3, x', linComb3]; ring
      rw [this, hγk]; ring
    have hα_nn : 0 ≤ dot3 α x' := by rw [hα_lin]; positivity
    have hβ_nn : 0 ≤ dot3 β x' := by rw [hβ_lin]; positivity
    have hγ_pos : 0 < dot3 γ x' := by rw [hγ_lin]; positivity
    have hab_pos : 0 < dot3 α x' + dot3 β x' := by rw [hα_lin, hβ_lin]; nlinarith
    refine ⟨x', ?_, ⟨a, b, ha, hb, rfl⟩, hα_nn, hβ_nn, hab_pos, hγ_pos, ?_⟩
    · have hlin : dot3 M x' = a * dot3 M vk + b * dot3 M x := by dsimp [dot3, x', linComb3]; ring
      rw [hlin]; dsimp [a, b]
      rcases lt_trichotomy (dot3 M x) 0 with hxn | hxz | hxp
      · have hvkp : 0 < dot3 M vk := by nlinarith
        rw [abs_of_neg hxn, abs_of_pos hvkp]; ring
      · exact (hMx hxz).elim
      · have hvkn : dot3 M vk < 0 := by nlinarith
        rw [abs_of_pos hxp, abs_of_neg hvkn]; ring
    · unfold baryHeight
      have hden_x : 0 < dot3 α x + dot3 β x + dot3 γ x := by linarith
      have hden_x' : 0 < dot3 α x' + dot3 β x' + dot3 γ x' := by linarith
      rw [div_lt_div_iff₀ hden_x' hden_x, hγ_lin, hα_lin, hβ_lin]
      have hpos3 : 0 < dot3 γ x * (a * (dot3 α vk + dot3 β vk)) := mul_pos hγx (mul_pos ha habk)
      linarith
  rcases hchoice with h1 | h3
  · obtain ⟨x', hM0, hcomb, hα', hβ', hab', hγ', hlt⟩ := hbuild v₁ hα1 hβ1 hγ1 hab1 h1
    exact ⟨x', hM0, Or.inl hcomb, hα', hβ', hab', hγ', hlt⟩
  · obtain ⟨x', hM0, hcomb, hα', hβ', hab', hγ', hlt⟩ := hbuild v₃ hα3 hβ3 hγ3 hab3 h3
    exact ⟨x', hM0, Or.inr hcomb, hα', hβ', hab', hγ', hlt⟩

/-! ### 4. Kelly–Moser Weight Double Counting & Derivation of All 4 `Erdos210` Theorems -/

open scoped Classical in
/-- **Kelly–Moser Double Counting Lemma (Felsner Theorem 5.9):**
Given a finite set `s` of planar points and `O = ordinaryLines s`, if an attachment relation
`Att : ℝ² → AffineSubspace ℝ ℝ² → Prop` satisfies:
1. Every `L ∈ O` contains `2` points of `s` and is attached to at most `4` points of `s`,
2. Every `p ∈ s` has `6 ≤ 3 * #{L ∈ O : p ∈ L} + 2 * #{L ∈ O : Att p L}`,
then `3 * s.card ≤ 7 * (ordinaryLines s).card`. -/
theorem kelly_moser_double_count (s : Finset ℝ²)
    (Att : ℝ² → AffineSubspace ℝ ℝ² → Prop)
    (hcol_att : ∀ L ∈ ordinaryLines s, (s.filter (fun p => Att p L)).card ≤ 4)
    (hrow : ∀ p ∈ s,
      6 ≤ 3 * ((ordinaryLines s).filter (fun L => p ∈ L)).card +
          2 * ((ordinaryLines s).filter (fun L => Att p L)).card) :
    3 * s.card ≤ 7 * (ordinaryLines s).card := by
  let O := ordinaryLines s
  have hcol_inc : ∀ L ∈ O, (s.filter (fun p => p ∈ L)).card = 2 := by
    intro L hL
    dsimp [O, ordinaryLines] at hL
    exact (Finset.mem_filter.mp hL).2
  have hsum_inc : (∑ p ∈ s, (O.filter (fun L => p ∈ L)).card) =
      ∑ L ∈ O, (s.filter (fun p => p ∈ L)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hsum_att : (∑ p ∈ s, (O.filter (fun L => Att p L)).card) =
      ∑ L ∈ O, (s.filter (fun p => Att p L)).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : 6 * s.card ≤
      ∑ p ∈ s, (3 * (O.filter (fun L => p ∈ L)).card + 2 * (O.filter (fun L => Att p L)).card) := by
    calc 6 * s.card = ∑ _p ∈ s, 6 := by simp [Nat.mul_comm]
      _ ≤ ∑ p ∈ s, (3 * (O.filter (fun L => p ∈ L)).card + 2 * (O.filter (fun L => Att p L)).card) :=
        Finset.sum_le_sum hrow
  have hhigh : (∑ p ∈ s, (3 * (O.filter (fun L => p ∈ L)).card + 2 * (O.filter (fun L => Att p L)).card)) ≤
      14 * O.card := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_inc, hsum_att]
    have h1 : (∑ L ∈ O, (s.filter (fun p => p ∈ L)).card) = 2 * O.card := by
      calc (∑ L ∈ O, (s.filter (fun p => p ∈ L)).card) = ∑ _L ∈ O, 2 := Finset.sum_congr rfl hcol_inc
        _ = 2 * O.card := by simp [Nat.mul_comm]
    have h2 : (∑ L ∈ O, (s.filter (fun p => Att p L)).card) ≤ 4 * O.card := by
      calc (∑ L ∈ O, (s.filter (fun p => Att p L)).card) ≤ ∑ _L ∈ O, 4 := Finset.sum_le_sum hcol_att
        _ = 4 * O.card := by simp [Nat.mul_comm]
    omega
  have hcomb := hlow.trans hhigh
  dsimp [O] at hcomb
  omega

/-- Master Corollary Generator: Once `3 * n ≤ 7 * f n` (`hKM`), the near-pencil upper bound
`∀ n ≥ 3, f n ≤ n` (`hUpper`), and the explicit 7-point upper bound `f 7 ≤ 3` (`hKM7`, proved
in `Erdos210Seven/Seven.lean`) hold, ALL FOUR target declarations follow immediately! -/
theorem all_four_erdos_210_of_kelly_moser
    (hKM : ∀ n : ℕ, 3 ≤ n → 3 * n ≤ 7 * f n)
    (hUpper : ∀ n : ℕ, 3 ≤ n → f n ≤ n)
    (hKM7 : f 7 ≤ 3) :
    (Tendsto f atTop atTop) ∧
    (∀ n : ℕ, 3 ≤ n → 3 * n ≤ 7 * f n) ∧
    ((fun n : ℕ => (f n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ))) ∧
    (f 7 = 3) := by
  refine ⟨?_, hKM, ?_, ?_⟩
  · rw [tendsto_atTop]
    intro m
    filter_upwards [eventually_ge_atTop (max 3 (7 * m))] with n hn
    have hb := hKM n ((le_max_left _ _).trans hn)
    have hm := (le_max_right _ _).trans hn
    omega
  · refine ⟨Asymptotics.IsBigO.of_bound 1 ?_, Asymptotics.IsBigO.of_bound 7 ?_⟩
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hu : (f n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hUpper n hn
      simpa using hu
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hb := hKM n hn
      have hb' : n ≤ 7 * f n := by omega
      have hr : (n : ℝ) ≤ 7 * (f n : ℝ) := by exact_mod_cast hb'
      simpa using hr
  · have h7 := hKM 7 (by norm_num)
    omega


end Erdos210
