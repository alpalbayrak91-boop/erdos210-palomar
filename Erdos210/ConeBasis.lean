/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos210.Defs
public import Erdos210.KellyMoserCore
public import Erdos210.ConeGlue
import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Erdős Problem 210: Projective Simplicial Cone Basis, Ray-Sign Attachment & 3-Point Betweenness
-/

namespace Erdos210

open EuclideanGeometry
open scoped BigOperators

/-! ### 1. 3D Vector Proportionality & Dual Orthogonality Lemmas -/

lemma smul3_smul3 (a b : ℝ) (u : Vec3) : smul3 a (smul3 b u) = smul3 (a * b) u := by
  ext <;> dsimp [smul3] <;> ring

lemma dot3_smul3_left (c : ℝ) (u v : Vec3) : dot3 (smul3 c u) v = c * dot3 u v := by
  dsimp [dot3, smul3]; ring

lemma dot3_smul3_right (c : ℝ) (u v : Vec3) : dot3 u (smul3 c v) = c * dot3 u v := by
  dsimp [dot3, smul3]; ring

lemma dot3_linComb3_right (M : Vec3) (a : ℝ) (u : Vec3) (b : ℝ) (v : Vec3) :
    dot3 M (linComb3 a u b v) = a * dot3 M u + b * dot3 M v := by
  dsimp [dot3, linComb3]; ring

lemma cross3_smul3_left (c : ℝ) (u v : Vec3) : cross3 (smul3 c u) v = smul3 c (cross3 u v) := by
  ext <;> dsimp [cross3, smul3] <;> ring

lemma cross3_smul3_right (c : ℝ) (u v : Vec3) : cross3 u (smul3 c v) = smul3 c (cross3 u v) := by
  ext <;> dsimp [cross3, smul3] <;> ring

lemma dot3_self_pos {v : Vec3} (hv : v ≠ ⟨0, 0, 0⟩) : 0 < dot3 v v := by
  by_contra hle
  have hx0 : v.x = 0 := by dsimp [dot3] at hle; nlinarith [sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]
  have hy0 : v.y = 0 := by dsimp [dot3] at hle; nlinarith [sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]
  have hz0 : v.z = 0 := by dsimp [dot3] at hle; nlinarith [sq_nonneg v.x, sq_nonneg v.y, sq_nonneg v.z]
  apply hv; ext <;> assumption

lemma smul3_ne_zero {c : ℝ} {v : Vec3} (hc : c ≠ 0) (hv : v ≠ ⟨0, 0, 0⟩) :
    smul3 c v ≠ ⟨0, 0, 0⟩ := by
  intro h0; apply hv
  have hx := congrArg Vec3.x h0
  have hy := congrArg Vec3.y h0
  have hz := congrArg Vec3.z h0
  dsimp [smul3] at hx hy hz
  ext
  · exact (mul_eq_zero.mp hx).resolve_left hc
  · exact (mul_eq_zero.mp hy).resolve_left hc
  · exact (mul_eq_zero.mp hz).resolve_left hc

lemma orientPos_eq_smul3 (u v : Vec3) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ orientPos u v = smul3 σ u := by
  unfold orientPos
  split_ifs
  · exact ⟨1, Or.inl rfl, by ext <;> simp [smul3]⟩
  · exact ⟨-1, Or.inr rfl, rfl⟩

/-- If `cross3 a b = 0` and `b ≠ 0`, then `a` is an explicit scalar multiple of `b`. -/
lemma eq_smul3_of_cross3_eq_zero {a b : Vec3} (h : cross3 a b = ⟨0, 0, 0⟩) (hb : b ≠ ⟨0, 0, 0⟩) :
    a = smul3 (dot3 a b / dot3 b b) b := by
  have hbb : dot3 b b ≠ 0 := ne_of_gt (dot3_self_pos hb)
  have hx := congrArg Vec3.x h
  have hy := congrArg Vec3.y h
  have hz := congrArg Vec3.z h
  dsimp [cross3] at hx hy hz
  ext
  · dsimp [smul3]; rw [div_mul_eq_mul_div, eq_div_iff hbb]; dsimp [dot3]; linear_combination b.y * hz - b.z * hy
  · dsimp [smul3]; rw [div_mul_eq_mul_div, eq_div_iff hbb]; dsimp [dot3]; linear_combination b.z * hx - b.x * hz
  · dsimp [smul3]; rw [div_mul_eq_mul_div, eq_div_iff hbb]; dsimp [dot3]; linear_combination b.x * hy - b.y * hx

/-- Two vectors orthogonal to the same linearly independent pair `(u, v)` have zero cross product. -/
lemma cross3_eq_zero_of_ortho_pair {a b u v : Vec3}
    (hau : dot3 a u = 0) (hav : dot3 a v = 0)
    (hbu : dot3 b u = 0) (hbv : dot3 b v = 0)
    (huv : cross3 u v ≠ ⟨0, 0, 0⟩) :
    cross3 a b = ⟨0, 0, 0⟩ := by
  let n := cross3 u v
  have hnn : dot3 n n ≠ 0 := ne_of_gt (dot3_self_pos huv)
  have han : cross3 a n = ⟨0, 0, 0⟩ := by
    have : cross3 a n = linComb3 (dot3 a v) u (-dot3 a u) v := by
      ext <;> dsimp [n, cross3, dot3, linComb3] <;> ring
    rw [this, hau, hav]; ext <;> simp [linComb3]
  have hbn : cross3 b n = ⟨0, 0, 0⟩ := by
    have : cross3 b n = linComb3 (dot3 b v) u (-dot3 b u) v := by
      ext <;> dsimp [n, cross3, dot3, linComb3] <;> ring
    rw [this, hbu, hbv]; ext <;> simp [linComb3]
  have hnab : dot3 n (cross3 a b) = 0 := by
    have : dot3 n (cross3 a b) = dot3 a u * dot3 b v - dot3 a v * dot3 b u := by
      dsimp [n, dot3, cross3]; ring
    rw [this, hau, hav]; ring
  have hanx := congrArg Vec3.x han; have hany := congrArg Vec3.y han; have hanz := congrArg Vec3.z han
  have hbnx := congrArg Vec3.x hbn; have hbny := congrArg Vec3.y hbn; have hbnz := congrArg Vec3.z hbn
  have hmul_x : dot3 n n * (cross3 a b).x =
      dot3 n (cross3 a b) * n.x - dot3 a n * (cross3 b n).x + dot3 b n * (cross3 a n).x := by
    dsimp [dot3, cross3]; ring
  have hmul_y : dot3 n n * (cross3 a b).y =
      dot3 n (cross3 a b) * n.y - dot3 a n * (cross3 b n).y + dot3 b n * (cross3 a n).y := by
    dsimp [dot3, cross3]; ring
  have hmul_z : dot3 n n * (cross3 a b).z =
      dot3 n (cross3 a b) * n.z - dot3 a n * (cross3 b n).z + dot3 b n * (cross3 a n).z := by
    dsimp [dot3, cross3]; ring
  rw [hnab, hanx, hbnx] at hmul_x
  rw [hnab, hany, hbny] at hmul_y
  rw [hnab, hanz, hbnz] at hmul_z
  ext
  · exact (mul_eq_zero.mp (by linarith : dot3 n n * (cross3 a b).x = 0)).resolve_left hnn
  · exact (mul_eq_zero.mp (by linarith : dot3 n n * (cross3 a b).y = 0)).resolve_left hnn
  · exact (mul_eq_zero.mp (by linarith : dot3 n n * (cross3 a b).z = 0)).resolve_left hnn

/-- If `w ≠ 0` satisfies `dot3 (lift3 a) w = 0` and `dot3 (lift3 b) w = 0` (`a ≠ b`), then `w` is a
nonzero scalar multiple of `cross3 (lift3 a) (lift3 b)`. -/
lemma eq_smul3_cross3_of_ortho {a b : ℝ²} {w : Vec3} (hab : a ≠ b) (hw : w ≠ ⟨0, 0, 0⟩)
    (ha : dot3 (lift3 a) w = 0) (hb : dot3 (lift3 b) w = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ w = smul3 c (cross3 (lift3 a) (lift3 b)) := by
  let v := cross3 (lift3 a) (lift3 b)
  have hv_ne : v ≠ ⟨0, 0, 0⟩ := cross3_lift3_ne_zero hab
  have hcr : cross3 w v = ⟨0, 0, 0⟩ := by
    have : cross3 w v = linComb3 (dot3 (lift3 b) w) (lift3 a) (-dot3 (lift3 a) w) (lift3 b) := by
      ext <;> dsimp [v, cross3, dot3, linComb3] <;> ring
    rw [this, ha, hb]; ext <;> simp [linComb3]
  have heq := eq_smul3_of_cross3_eq_zero hcr hv_ne
  refine ⟨dot3 w v / dot3 v v, ?_, heq⟩
  intro hc0
  rw [hc0] at heq
  apply hw; rw [heq]; ext <;> simp [smul3]

/-- Two points `a, b ∈ ℝ²` whose lifts both vanish on two non-proportional vectors `u, v` are equal. -/
lemma eq_of_lift3_ortho_pair {a b : ℝ²} {u v : Vec3} (huv : cross3 u v ≠ ⟨0, 0, 0⟩)
    (hau : dot3 (lift3 a) u = 0) (hav : dot3 (lift3 a) v = 0)
    (hbu : dot3 (lift3 b) u = 0) (hbv : dot3 (lift3 b) v = 0) :
    a = b := by
  by_contra hab
  exact cross3_lift3_ne_zero hab (cross3_eq_zero_of_ortho_pair hau hav hbu hbv huv)

/-! ### 2. Ray-Sign Criterion for `IsLineAttached` -/

private lemma sgnR_beq_mul_right (su sw : Bool) : sgnR (su == sw) * sgnR sw = sgnR su := by
  cases su <;> cases sw <;> simp [sgnR]

private lemma sgnR_beq_mul_left (su sw : Bool) : sgnR (su == sw) * sgnR su = sgnR sw := by
  cases su <;> cases sw <;> simp [sgnR]

theorem isLineAttached_of_ray_nonneg {s : Finset ℝ²} {u w p : ℝ²}
    (hus : u ∈ s) (hws : w ∈ s) (hps : p ∈ s) (huw : u ≠ w)
    (hpu : p ≠ u) (hpw : p ≠ w)
    (hord : ∀ t ∈ s, t ≠ u → t ≠ w → dot3 (lift3 t) (cross3 (lift3 u) (lift3 w)) ≠ 0)
    {xstar wu ww : Vec3} {sx cu cw : ℝ}
    (hsx : sx ≠ 0) (hxstar : xstar = smul3 sx (cross3 (lift3 u) (lift3 w)))
    (hcu : cu ≠ 0) (hwu : wu = smul3 cu (cross3 (lift3 u) (lift3 p)))
    (hcw : cw ≠ 0) (hww : ww = smul3 cw (cross3 (lift3 w) (lift3 p)))
    (hray : ∀ t ∈ s, t ≠ u → t ≠ w → t ≠ p →
      0 ≤ dot3 (orientPos (lift3 t) xstar) wu ∧
      0 ≤ dot3 (orientPos (lift3 t) xstar) ww) :
    IsLineAttached s p line[ℝ, u, w] := by
  classical
  let v := cross3 (lift3 u) (lift3 w)
  have hpv : dot3 (lift3 p) v ≠ 0 := hord p hps hpu hpw
  obtain ⟨σp, hσp_pm, hp_or⟩ := orientPos_eq_smul3 (lift3 p) v
  have hσp_ne : σp ≠ 0 := by rcases hσp_pm with rfl | rfl <;> norm_num
  let σx : ℝ := if 0 < sx then 1 else -1
  have hσx_ne : σx ≠ 0 := by dsimp [σx]; split_ifs <;> norm_num
  have hor_rel : ∀ t ∈ s, t ≠ u → t ≠ w →
      orientPos (lift3 t) xstar = smul3 σx (orientPos (lift3 t) v) := by
    intro t hts htu htw
    have htv : dot3 (lift3 t) v ≠ 0 := hord t hts htu htw
    have htx_eq : dot3 (lift3 t) xstar = sx * dot3 (lift3 t) v := by
      rw [hxstar, dot3_smul3_right]
    unfold orientPos
    rw [htx_eq]
    by_cases hsxp : 0 < sx
    · have hσ1 : σx = 1 := if_pos hsxp
      rw [hσ1]
      have hiff : (0 < sx * dot3 (lift3 t) v) ↔ (0 < dot3 (lift3 t) v) :=
        mul_pos_iff_of_pos_left hsxp
      by_cases htvp : 0 < dot3 (lift3 t) v
      · have h1 : 0 < sx * dot3 (lift3 t) v := hiff.mpr htvp
        simp only [htvp, h1, ↓reduceIte]; ext <;> simp [smul3]
      · have h1 : ¬ (0 < sx * dot3 (lift3 t) v) := fun hc => htvp (hiff.mp hc)
        simp only [htvp, h1, ↓reduceIte]; ext <;> simp [smul3]
    · have hsxn : sx < 0 := lt_of_le_of_ne (le_of_not_gt hsxp) hsx
      have hσm1 : σx = -1 := if_neg hsxp
      rw [hσm1]
      by_cases htvp : 0 < dot3 (lift3 t) v
      · have h1 : ¬ (0 < sx * dot3 (lift3 t) v) := by nlinarith
        simp only [htvp, h1, ↓reduceIte]
      · have htvn : dot3 (lift3 t) v < 0 := lt_of_le_of_ne (le_of_not_gt htvp) htv
        have h1 : 0 < sx * dot3 (lift3 t) v := by nlinarith
        simp only [htvp, h1, ↓reduceIte]; ext <;> dsimp [smul3] <;> ring
  let su : Bool := decide (0 < σx * cw * σp)
  let sw : Bool := decide (0 < -σx * cu * σp)
  have hsu_pos : 0 < sgnR su * (σx * cw * σp) := by
    have hne : σx * cw * σp ≠ 0 := mul_ne_zero (mul_ne_zero hσx_ne hcw) hσp_ne
    by_cases h : 0 < σx * cw * σp
    · have hsu_t : su = true := decide_eq_true h
      rw [hsu_t]; dsimp [sgnR]; linarith
    · have hsu_f : su = false := decide_eq_false h
      have hlt : σx * cw * σp < 0 := lt_of_le_of_ne (le_of_not_gt h) hne
      rw [hsu_f]; dsimp [sgnR]; linarith
  have hsw_pos : 0 < sgnR sw * (-σx * cu * σp) := by
    have hne : -σx * cu * σp ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hσx_ne) hcu) hσp_ne
    by_cases h : 0 < -σx * cu * σp
    · have hsw_t : sw = true := decide_eq_true h
      rw [hsw_t]; dsimp [sgnR]; linarith
    · have hsw_f : sw = false := decide_eq_false h
      have hlt : -σx * cu * σp < 0 := lt_of_le_of_ne (le_of_not_gt h) hne
      rw [hsw_f]; dsimp [sgnR]; linarith
  refine ⟨u, hus, w, hws, huw, rfl, su, sw, hps, hpu, hpw, fun t hts htu htw => ?_⟩
  have hrP : coneRayP u w p su sw = smul3 (sgnR su * σp) (cross3 (lift3 w) (lift3 p)) := by
    unfold coneRayP
    change smul3 (sgnR (su == sw)) (cross3 (smul3 (sgnR sw) (lift3 w)) (orientPos (lift3 p) v)) = _
    rw [hp_or, cross3_smul3_left, cross3_smul3_right, smul3_smul3, smul3_smul3]
    have h1 := sgnR_beq_mul_right su sw
    congr 1; linear_combination σp * h1
  have hrQ : coneRayQ u w p su sw = smul3 (-sgnR sw * σp) (cross3 (lift3 u) (lift3 p)) := by
    unfold coneRayQ
    change smul3 (sgnR (su == sw)) (cross3 (orientPos (lift3 p) v) (smul3 (sgnR su) (lift3 u))) = _
    rw [hp_or, cross3_smul3_left, cross3_smul3_right, smul3_smul3, smul3_smul3]
    have h1 := sgnR_beq_mul_left su sw
    have hanti : cross3 (lift3 p) (lift3 u) = smul3 (-1) (cross3 (lift3 u) (lift3 p)) := by
      ext <;> dsimp [cross3, smul3] <;> ring
    rw [hanti, smul3_smul3]
    congr 1; linear_combination -σp * h1
  by_cases htp : t = p
  · subst htp
    rw [hrP, hrQ, hp_or]
    have h0w : dot3 (lift3 t) (cross3 (lift3 w) (lift3 t)) = 0 := dot3_cross3_self_right _ _
    have h0u : dot3 (lift3 t) (cross3 (lift3 u) (lift3 t)) = 0 := dot3_cross3_self_right _ _
    simp [dot3_smul3_left, dot3_smul3_right, h0w, h0u]
  · obtain ⟨h_wu, h_ww⟩ := hray t hts htu htw htp
    rw [hor_rel t hts htu htw, hwu, dot3_smul3_left, dot3_smul3_right] at h_wu
    rw [hor_rel t hts htu htw, hww, dot3_smul3_left, dot3_smul3_right] at h_ww
    rw [hrP, hrQ, dot3_smul3_right, dot3_smul3_right]
    have hσx_sq : σx * σx = 1 := by dsimp [σx]; split_ifs <;> norm_num
    have hcw_sq : 0 < cw * cw := mul_self_pos.mpr hcw
    have hcu_sq : 0 < cu * cu := mul_self_pos.mpr hcu
    constructor
    · let Dw := dot3 (orientPos (lift3 t) v) (cross3 (lift3 w) (lift3 p))
      change 0 ≤ (sgnR su * σp) * Dw
      change 0 ≤ σx * (cw * Dw) at h_ww
      have hprod : 0 ≤ (sgnR su * (σx * cw * σp)) * (σx * (cw * Dw)) :=
        mul_nonneg (le_of_lt hsu_pos) h_ww
      have hring : (sgnR su * (σx * cw * σp)) * (σx * (cw * Dw)) =
          (σx * σx) * (cw * cw) * ((sgnR su * σp) * Dw) := by ring
      rw [hring, hσx_sq, one_mul] at hprod
      exact nonneg_of_mul_nonneg_right hprod hcw_sq
    · let Du := dot3 (orientPos (lift3 t) v) (cross3 (lift3 u) (lift3 p))
      change 0 ≤ (-sgnR sw * σp) * Du
      change 0 ≤ σx * (cu * Du) at h_wu
      have hprod : 0 ≤ (sgnR sw * (-σx * cu * σp)) * (σx * (cu * Du)) :=
        mul_nonneg (le_of_lt hsw_pos) h_wu
      have hring : (sgnR sw * (-σx * cu * σp)) * (σx * (cu * Du)) =
          (σx * σx) * (cu * cu) * ((-sgnR sw * σp) * Du) := by ring
      rw [hring, hσx_sq, one_mul] at hprod
      exact nonneg_of_mul_nonneg_right hprod hcu_sq

/-! ### 3. Simplicial Cone Extreme Rays & Dual Cramer Basis -/

noncomputable def coneE1 (α β γ : Vec3) : Vec3 := orientPos (cross3 β γ) α
noncomputable def coneE2 (α β γ : Vec3) : Vec3 := orientPos (cross3 γ α) β
noncomputable def coneE3 (α β γ : Vec3) : Vec3 := orientPos (cross3 α β) γ

lemma coneE1_props {α β γ : Vec3} (hdet : dot3 γ (cross3 α β) ≠ 0) :
    0 < dot3 α (coneE1 α β γ) ∧ dot3 β (coneE1 α β γ) = 0 ∧ dot3 γ (coneE1 α β γ) = 0 := by
  have h1 : dot3 (cross3 β γ) α ≠ 0 := by
    have : dot3 (cross3 β γ) α = dot3 γ (cross3 α β) := by dsimp [dot3, cross3]; ring
    rwa [this]
  obtain ⟨σ, _, heq⟩ := orientPos_eq_smul3 (cross3 β γ) α
  refine ⟨by rw [dot3_comm]; exact dot3_orientPos_pos h1, ?_, ?_⟩
  · unfold coneE1; rw [heq, dot3_smul3_right, dot3_cross3_self_left, mul_zero]
  · unfold coneE1; rw [heq, dot3_smul3_right, dot3_cross3_self_right, mul_zero]

lemma coneE2_props {α β γ : Vec3} (hdet : dot3 γ (cross3 α β) ≠ 0) :
    dot3 α (coneE2 α β γ) = 0 ∧ 0 < dot3 β (coneE2 α β γ) ∧ dot3 γ (coneE2 α β γ) = 0 := by
  have h2 : dot3 (cross3 γ α) β ≠ 0 := by
    have : dot3 (cross3 γ α) β = dot3 γ (cross3 α β) := by dsimp [dot3, cross3]; ring
    rwa [this]
  obtain ⟨σ, _, heq⟩ := orientPos_eq_smul3 (cross3 γ α) β
  refine ⟨?_, by rw [dot3_comm]; exact dot3_orientPos_pos h2, ?_⟩
  · unfold coneE2; rw [heq, dot3_smul3_right, dot3_cross3_self_right, mul_zero]
  · unfold coneE2; rw [heq, dot3_smul3_right, dot3_cross3_self_left, mul_zero]

lemma coneE3_props {α β γ : Vec3} (hdet : dot3 γ (cross3 α β) ≠ 0) :
    dot3 α (coneE3 α β γ) = 0 ∧ dot3 β (coneE3 α β γ) = 0 ∧ 0 < dot3 γ (coneE3 α β γ) := by
  have h3 : dot3 (cross3 α β) γ ≠ 0 := by rw [dot3_comm]; exact hdet
  obtain ⟨σ, _, heq⟩ := orientPos_eq_smul3 (cross3 α β) γ
  refine ⟨?_, ?_, by rw [dot3_comm]; exact dot3_orientPos_pos h3⟩
  · unfold coneE3; rw [heq, dot3_smul3_right, dot3_cross3_self_left, mul_zero]
  · unfold coneE3; rw [heq, dot3_smul3_right, dot3_cross3_self_right, mul_zero]

theorem vec3_decomp_cone {α β γ : Vec3} (hdet : dot3 γ (cross3 α β) ≠ 0) (x : Vec3) :
    x = linComb3 (dot3 α x / dot3 α (coneE1 α β γ)) (coneE1 α β γ)
          1 (linComb3 (dot3 β x / dot3 β (coneE2 α β γ)) (coneE2 α β γ)
              (dot3 γ x / dot3 γ (coneE3 α β γ)) (coneE3 α β γ)) := by
  obtain ⟨σ1, hσ1, he1⟩ := orientPos_eq_smul3 (cross3 β γ) α
  obtain ⟨σ2, hσ2, he2⟩ := orientPos_eq_smul3 (cross3 γ α) β
  obtain ⟨σ3, hσ3, he3⟩ := orientPos_eq_smul3 (cross3 α β) γ
  have hd1 : dot3 α (coneE1 α β γ) = σ1 * dot3 γ (cross3 α β) := by
    unfold coneE1; rw [he1, dot3_smul3_right]; dsimp [dot3, cross3]; ring
  have hd2 : dot3 β (coneE2 α β γ) = σ2 * dot3 γ (cross3 α β) := by
    unfold coneE2; rw [he2, dot3_smul3_right]; dsimp [dot3, cross3]; ring
  have hd3 : dot3 γ (coneE3 α β γ) = σ3 * dot3 γ (cross3 α β) := by
    unfold coneE3; rw [he3, dot3_smul3_right]
  have hσ1_ne : σ1 ≠ 0 := by rcases hσ1 with rfl | rfl <;> norm_num
  have hσ2_ne : σ2 ≠ 0 := by rcases hσ2 with rfl | rfl <;> norm_num
  have hσ3_ne : σ3 ≠ 0 := by rcases hσ3 with rfl | rfl <;> norm_num
  have hσ1_sq : σ1 * σ1 = 1 := by rcases hσ1 with rfl | rfl <;> norm_num
  have hσ2_sq : σ2 * σ2 = 1 := by rcases hσ2 with rfl | rfl <;> norm_num
  have hσ3_sq : σ3 * σ3 = 1 := by rcases hσ3 with rfl | rfl <;> norm_num
  let D := dot3 γ (cross3 α β)
  have h1D : dot3 α x / (σ1 * D) * σ1 = dot3 α x / D := by
    rw [div_mul_eq_mul_div, mul_comm (dot3 α x) σ1, mul_div_mul_left _ _ hσ1_ne]
  have h2D : dot3 β x / (σ2 * D) * σ2 = dot3 β x / D := by
    rw [div_mul_eq_mul_div, mul_comm (dot3 β x) σ2, mul_div_mul_left _ _ hσ2_ne]
  have h3D : dot3 γ x / (σ3 * D) * σ3 = dot3 γ x / D := by
    rw [div_mul_eq_mul_div, mul_comm (dot3 γ x) σ3, mul_div_mul_left _ _ hσ3_ne]
  unfold coneE1 coneE2 coneE3 at *
  rw [hd1, hd2, hd3, he1, he2, he3]
  ext
  · apply mul_left_cancel₀ hdet
    dsimp [linComb3, smul3]
    have hr : D * (dot3 α x / (σ1 * D) * (σ1 * (cross3 β γ).x) +
        1 * (dot3 β x / (σ2 * D) * (σ2 * (cross3 γ α).x) + dot3 γ x / (σ3 * D) * (σ3 * (cross3 α β).x))) =
        (dot3 α x / (σ1 * D) * σ1 * D) * (cross3 β γ).x +
        (dot3 β x / (σ2 * D) * σ2 * D) * (cross3 γ α).x +
        (dot3 γ x / (σ3 * D) * σ3 * D) * (cross3 α β).x := by ring
    rw [hr, h1D, h2D, h3D, div_mul_cancel₀ _ hdet, div_mul_cancel₀ _ hdet, div_mul_cancel₀ _ hdet]
    dsimp [D, dot3, cross3]; ring
  · apply mul_left_cancel₀ hdet
    dsimp [linComb3, smul3]
    have hr : D * (dot3 α x / (σ1 * D) * (σ1 * (cross3 β γ).y) +
        1 * (dot3 β x / (σ2 * D) * (σ2 * (cross3 γ α).y) + dot3 γ x / (σ3 * D) * (σ3 * (cross3 α β).y))) =
        (dot3 α x / (σ1 * D) * σ1 * D) * (cross3 β γ).y +
        (dot3 β x / (σ2 * D) * σ2 * D) * (cross3 γ α).y +
        (dot3 γ x / (σ3 * D) * σ3 * D) * (cross3 α β).y := by ring
    rw [hr, h1D, h2D, h3D, div_mul_cancel₀ _ hdet, div_mul_cancel₀ _ hdet, div_mul_cancel₀ _ hdet]
    dsimp [D, dot3, cross3]; ring
  · apply mul_left_cancel₀ hdet
    dsimp [linComb3, smul3]
    have hr : D * (dot3 α x / (σ1 * D) * (σ1 * (cross3 β γ).z) +
        1 * (dot3 β x / (σ2 * D) * (σ2 * (cross3 γ α).z) + dot3 γ x / (σ3 * D) * (σ3 * (cross3 α β).z))) =
        (dot3 α x / (σ1 * D) * σ1 * D) * (cross3 β γ).z +
        (dot3 β x / (σ2 * D) * σ2 * D) * (cross3 γ α).z +
        (dot3 γ x / (σ3 * D) * σ3 * D) * (cross3 α β).z := by ring
    rw [hr, h1D, h2D, h3D, div_mul_cancel₀ _ hdet, div_mul_cancel₀ _ hdet, div_mul_cancel₀ _ hdet]
    dsimp [D, dot3, cross3]; ring

lemma dot3_decomp_cone {α β γ : Vec3} (hdet : dot3 γ (cross3 α β) ≠ 0) (M x : Vec3) :
    dot3 M x =
      (dot3 α x / dot3 α (coneE1 α β γ)) * dot3 M (coneE1 α β γ) +
      (dot3 β x / dot3 β (coneE2 α β γ)) * dot3 M (coneE2 α β γ) +
      (dot3 γ x / dot3 γ (coneE3 α β γ)) * dot3 M (coneE3 α β γ) := by
  conv_lhs => rw [vec3_decomp_cone hdet x]
  dsimp [dot3, linComb3]; ring

/-! ### 4. Half-Closed Cone `InConeSharp` and 3-Point Base Betweenness -/

def InConeSharp (α β γ v : Vec3) : Prop :=
  0 ≤ dot3 α v ∧ 0 ≤ dot3 β v ∧ 0 < dot3 α v + dot3 β v ∧ 0 < dot3 γ v

theorem three_base_points_middle {α β γ : Vec3} (hdet : dot3 γ (cross3 α β) ≠ 0)
    (f : Fin 3 → Vec3)
    (hα : ∀ i, 0 ≤ dot3 α (f i))
    (hβ : ∀ i, 0 ≤ dot3 β (f i))
    (hγ : ∀ i, dot3 γ (f i) = 0)
    (hab : ∀ i, 0 < dot3 α (f i) + dot3 β (f i))
    (hpair : ∀ i j, i ≠ j → cross3 (f i) (f j) ≠ ⟨0, 0, 0⟩) :
    ∃ i₁ i₂ i₃ : Fin 3, i₂ ≠ i₁ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃ ∧
      0 < dot3 α (f i₂) ∧ 0 < dot3 β (f i₂) ∧
      ∃ (c₁ c₃ t : ℝ), 0 < c₁ ∧ 0 < c₃ ∧ 0 < t ∧ t < 1 ∧
        f i₂ = linComb3 (1 - t) (smul3 c₁ (f i₁)) t (smul3 c₃ (f i₃)) := by
  let d1 := dot3 α (coneE1 α β γ)
  let d2 := dot3 β (coneE2 α β γ)
  have hd1 : 0 < d1 := (coneE1_props hdet).1
  have hd2 : 0 < d2 := (coneE2_props hdet).2.1
  let A : Fin 3 → ℝ := fun i => dot3 α (f i) / d1
  let B : Fin 3 → ℝ := fun i => dot3 β (f i) / d2
  have hA_nn : ∀ i, 0 ≤ A i := fun i => div_nonneg (hα i) (le_of_lt hd1)
  have hB_nn : ∀ i, 0 ≤ B i := fun i => div_nonneg (hβ i) (le_of_lt hd2)
  have hS_pos : ∀ i, 0 < A i + B i := by
    intro i
    rcases lt_or_eq_of_le (hα i) with hαp | hα0
    · exact add_pos_of_pos_of_nonneg (div_pos hαp hd1) (hB_nn i)
    · have hβp : 0 < dot3 β (f i) := by have := hab i; linarith
      exact add_pos_of_nonneg_of_pos (hA_nn i) (div_pos hβp hd2)
  have hf_eq : ∀ i, f i = linComb3 (A i) (coneE1 α β γ) (B i) (coneE2 α β γ) := by
    intro i
    have hdec := vec3_decomp_cone hdet (f i)
    rw [hγ i, zero_div] at hdec
    rw [hdec]; ext <;> dsimp [linComb3, A, B, d1, d2] <;> ring
  let lam : Fin 3 → ℝ := fun i => B i / (A i + B i)
  have hlam_inj : Function.Injective lam := by
    intro i j hij
    by_contra hne
    have hsi := ne_of_gt (hS_pos i)
    have hsj := ne_of_gt (hS_pos j)
    have hcross_AB : B i * A j = A i * B j := by
      dsimp [lam] at hij
      rw [div_eq_div_iff hsi hsj] at hij
      linarith
    apply hpair i j hne
    rw [hf_eq i, hf_eq j]
    have hcr_eq : cross3 (linComb3 (A i) (coneE1 α β γ) (B i) (coneE2 α β γ))
        (linComb3 (A j) (coneE1 α β γ) (B j) (coneE2 α β γ)) =
        smul3 (A i * B j - B i * A j) (cross3 (coneE1 α β γ) (coneE2 α β γ)) := by
      ext <;> dsimp [cross3, linComb3, smul3] <;> ring
    rw [hcr_eq, sub_eq_zero.mpr hcross_AB.symm]
    ext <;> simp [smul3]
  let π : Equiv.Perm (Fin 3) := Tuple.sort lam
  have hmono := Tuple.monotone_sort lam
  have h01_ne : π 0 ≠ π 1 := fun h => by have := π.injective h; omega
  have h12_ne : π 1 ≠ π 2 := fun h => by have := π.injective h; omega
  have h02_ne : π 0 ≠ π 2 := fun h => by have := π.injective h; omega
  have hlt01 : lam (π 0) < lam (π 1) :=
    lt_of_le_of_ne (hmono (show (0 : Fin 3) ≤ 1 by decide)) (fun h => h01_ne (hlam_inj h))
  have hlt12 : lam (π 1) < lam (π 2) :=
    lt_of_le_of_ne (hmono (show (1 : Fin 3) ≤ 2 by decide)) (fun h => h12_ne (hlam_inj h))
  have hlam0_nn : 0 ≤ lam (π 0) := div_nonneg (hB_nn _) (le_of_lt (hS_pos _))
  have hlam2_le1 : lam (π 2) ≤ 1 := by
    dsimp [lam]; rw [div_le_one (hS_pos _)]; linarith [hA_nn (π 2)]
  have hlam1_pos : 0 < lam (π 1) := lt_of_le_of_lt hlam0_nn hlt01
  have hlam1_lt1 : lam (π 1) < 1 := lt_of_lt_of_le hlt12 hlam2_le1
  have hB1_pos : 0 < B (π 1) := by
    dsimp [lam] at hlam1_pos
    exact (div_pos_iff_of_pos_right (hS_pos (π 1))).mp hlam1_pos
  have hA1_pos : 0 < A (π 1) := by
    dsimp [lam] at hlam1_lt1
    rw [div_lt_one (hS_pos (π 1))] at hlam1_lt1
    linarith
  have hα1_pos : 0 < dot3 α (f (π 1)) := by
    dsimp [A] at hA1_pos; exact (div_pos_iff_of_pos_right hd1).mp hA1_pos
  have hβ1_pos : 0 < dot3 β (f (π 1)) := by
    dsimp [B] at hB1_pos; exact (div_pos_iff_of_pos_right hd2).mp hB1_pos
  let t : ℝ := (lam (π 1) - lam (π 0)) / (lam (π 2) - lam (π 0))
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let S0 := A (π 0) + B (π 0)
  let S1 := A (π 1) + B (π 1)
  let S2 := A (π 2) + B (π 2)
  have hS0 : S0 ≠ 0 := ne_of_gt (hS_pos (π 0))
  have hS2 : S2 ≠ 0 := ne_of_gt (hS_pos (π 2))
  have hdiff_ne : lam (π 2) - lam (π 0) ≠ 0 := ne_of_gt (by linarith)
  refine ⟨π 0, π 1, π 2, h01_ne.symm, h12_ne, h02_ne, hα1_pos, hβ1_pos,
    S1 / S0, S1 / S2, t, div_pos (hS_pos (π 1)) (hS_pos (π 0)),
    div_pos (hS_pos (π 1)) (hS_pos (π 2)), ht0, ht1, ?_⟩
  rw [hf_eq (π 0), hf_eq (π 1), hf_eq (π 2)]
  have hB0 : S1 / S0 * B (π 0) = S1 * lam (π 0) := by dsimp [lam, S0]; ring
  have hB2 : S1 / S2 * B (π 2) = S1 * lam (π 2) := by dsimp [lam, S2]; ring
  have hB1 : S1 * lam (π 1) = B (π 1) := by
    dsimp [lam, S1]; exact mul_div_cancel₀ (B (π 1)) (ne_of_gt (hS_pos (π 1)))
  have ht_comb : (1 - t) * lam (π 0) + t * lam (π 2) = lam (π 1) := by
    dsimp [t]
    have hmul : (lam (π 1) - lam (π 0)) / (lam (π 2) - lam (π 0)) * (lam (π 2) - lam (π 0)) =
        lam (π 1) - lam (π 0) := div_mul_cancel₀ _ hdiff_ne
    linear_combination hmul
  have hB_eq : (1 - t) * (S1 / S0 * B (π 0)) + t * (S1 / S2 * B (π 2)) = B (π 1) := by
    rw [hB0, hB2]
    calc (1 - t) * (S1 * lam (π 0)) + t * (S1 * lam (π 2))
        = S1 * ((1 - t) * lam (π 0) + t * lam (π 2)) := by ring
      _ = S1 * lam (π 1) := by rw [ht_comb]
      _ = B (π 1) := hB1
  have hA_eq : (1 - t) * (S1 / S0 * A (π 0)) + t * (S1 / S2 * A (π 2)) = A (π 1) := by
    have hAB0 : S1 / S0 * A (π 0) + S1 / S0 * B (π 0) = S1 := by
      calc S1 / S0 * A (π 0) + S1 / S0 * B (π 0) = S1 / S0 * S0 := by dsimp [S0]; ring
        _ = S1 := div_mul_cancel₀ S1 hS0
    have hAB2 : S1 / S2 * A (π 2) + S1 / S2 * B (π 2) = S1 := by
      calc S1 / S2 * A (π 2) + S1 / S2 * B (π 2) = S1 / S2 * S2 := by dsimp [S2]; ring
        _ = S1 := div_mul_cancel₀ S1 hS2
    have hsum : ((1 - t) * (S1 / S0 * A (π 0)) + t * (S1 / S2 * A (π 2))) +
        ((1 - t) * (S1 / S0 * B (π 0)) + t * (S1 / S2 * B (π 2))) = A (π 1) + B (π 1) := by
      calc ((1 - t) * (S1 / S0 * A (π 0)) + t * (S1 / S2 * A (π 2))) +
            ((1 - t) * (S1 / S0 * B (π 0)) + t * (S1 / S2 * B (π 2)))
          = (1 - t) * (S1 / S0 * A (π 0) + S1 / S0 * B (π 0)) +
            t * (S1 / S2 * A (π 2) + S1 / S2 * B (π 2)) := by ring
        _ = (1 - t) * S1 + t * S1 := by rw [hAB0, hAB2]
        _ = S1 := by ring
        _ = A (π 1) + B (π 1) := rfl
    linarith
  have hcomb_eq : linComb3 (1 - t) (smul3 (S1 / S0) (linComb3 (A (π 0)) (coneE1 α β γ) (B (π 0)) (coneE2 α β γ)))
      t (smul3 (S1 / S2) (linComb3 (A (π 2)) (coneE1 α β γ) (B (π 2)) (coneE2 α β γ))) =
      linComb3 ((1 - t) * (S1 / S0 * A (π 0)) + t * (S1 / S2 * A (π 2))) (coneE1 α β γ)
        ((1 - t) * (S1 / S0 * B (π 0)) + t * (S1 / S2 * B (π 2))) (coneE2 α β γ) := by
    ext <;> dsimp [linComb3, smul3] <;> ring
  rw [hcomb_eq, hA_eq, hB_eq]

end Erdos210
