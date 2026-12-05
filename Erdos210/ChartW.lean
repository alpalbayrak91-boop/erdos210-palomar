/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos210.Defs
public import Erdos210.KellyMoserCore
public import Erdos210.ConeGlue
public import Erdos210.ConeBasis
public import Erdos210.ConeSideFree
public import Erdos210.ConeLemma56
import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

/-!
# Erdős Problem 210: Generic Affine Chart `Π_W` and First Ordinary Attachment (Felsner Lemma 5.7 Step 1)
-/

namespace Erdos210

open EuclideanGeometry
open scoped BigOperators

/-! ### 1. Generic Chart Vector `W` Avoiding Finitely Many Nonzero Dual Vertices -/

theorem exists_generic_W (s : Finset ℝ²) :
    ∃ W : Vec3, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → dot3 W (cross3 (lift3 a) (lift3 b)) ≠ 0 := by
  classical
  let V : Finset Vec3 :=
    ((s ×ˢ s).filter fun q => q.1 ≠ q.2).image fun q => cross3 (lift3 q.1) (lift3 q.2)
  have hV_nz : ∀ v ∈ V, v ≠ ⟨0, 0, 0⟩ := by
    intro v hv
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hv
    exact cross3_lift3_ne_zero (Finset.mem_filter.mp hab).2
  obtain ⟨t₁, ht₁⟩ := Infinite.exists_notMem_finset (V.image fun v : Vec3 => -v.x / v.y)
  have hstep1 : ∀ v ∈ V, v.x + t₁ * v.y ≠ 0 ∨ (v.x = 0 ∧ v.y = 0 ∧ v.z ≠ 0) := by
    intro v hv
    by_cases hxy : v.x + t₁ * v.y = 0
    · right
      have hvy0 : v.y = 0 := by
        by_contra hvy
        apply ht₁
        refine Finset.mem_image.mpr ⟨v, hv, ?_⟩
        rw [div_eq_iff hvy]; linarith
      have hvx0 : v.x = 0 := by rwa [hvy0, mul_zero, add_zero] at hxy
      have hvz0 : v.z ≠ 0 := fun hz => hV_nz v hv (by ext <;> assumption)
      exact ⟨hvx0, hvy0, hvz0⟩
    · exact Or.inl hxy
  obtain ⟨t₂, ht₂⟩ := Infinite.exists_notMem_finset (V.image fun v : Vec3 => -(v.x + t₁ * v.y) / v.z)
  refine ⟨⟨1, t₁, t₂⟩, fun a has b hbs hab hdot0 => ?_⟩
  let v := cross3 (lift3 a) (lift3 b)
  have hvV : v ∈ V := Finset.mem_image.mpr ⟨(a, b),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨has, hbs⟩, hab⟩, rfl⟩
  have hsum0 : (v.x + t₁ * v.y) + t₂ * v.z = 0 := by
    dsimp [dot3] at hdot0; linarith
  by_cases hvz : v.z = 0
  · rw [hvz, mul_zero, add_zero] at hsum0
    rcases hstep1 v hvV with hne | ⟨_, _, hvz_ne⟩
    · exact hne hsum0
    · exact hvz_ne hvz
  · apply ht₂
    refine Finset.mem_image.mpr ⟨v, hvV, ?_⟩
    rw [div_eq_iff hvz]; linarith

/-- Normalized affine chart dual vertex in `Π_W = { dot3 W x = 1 }`. -/
noncomputable def chartPt (W : Vec3) (a b : ℝ²) : Vec3 :=
  smul3 (1 / dot3 W (cross3 (lift3 a) (lift3 b))) (cross3 (lift3 a) (lift3 b))

lemma dot3_W_chartPt {W : Vec3} {a b : ℝ²} (hW : dot3 W (cross3 (lift3 a) (lift3 b)) ≠ 0) :
    dot3 W (chartPt W a b) = 1 := by
  unfold chartPt
  rw [dot3_smul3_right, one_div_mul_cancel hW]

lemma dot3_lift3_left_chartPt (W : Vec3) (a b : ℝ²) :
    dot3 (lift3 a) (chartPt W a b) = 0 := by
  unfold chartPt
  rw [dot3_smul3_right, dot3_cross3_self_left, mul_zero]

lemma dot3_lift3_right_chartPt (W : Vec3) (a b : ℝ²) :
    dot3 (lift3 b) (chartPt W a b) = 0 := by
  unfold chartPt
  rw [dot3_smul3_right, dot3_cross3_self_right, mul_zero]

lemma chartPt_comm (W : Vec3) (a b : ℝ²) : chartPt W b a = chartPt W a b := by
  unfold chartPt
  have hanti : cross3 (lift3 b) (lift3 a) = smul3 (-1) (cross3 (lift3 a) (lift3 b)) := by
    ext <;> dsimp [cross3, smul3] <;> ring
  rw [hanti, dot3_smul3_right, smul3_smul3]
  by_cases hd : dot3 W (cross3 (lift3 a) (lift3 b)) = 0
  · simp [hd, smul3]
  · congr 1
    rw [one_div, one_div, mul_inv_rev]
    ring

lemma eq_chartPt_of_ortho {W : Vec3} {a b : ℝ²} {x : Vec3}
    (hab : a ≠ b) (hW : dot3 W (cross3 (lift3 a) (lift3 b)) ≠ 0)
    (hWx : dot3 W x = 1) (ha : dot3 (lift3 a) x = 0) (hb : dot3 (lift3 b) x = 0) :
    x = chartPt W a b := by
  have hx_ne : x ≠ ⟨0, 0, 0⟩ := fun h0 => by rw [h0] at hWx; simp [dot3] at hWx
  obtain ⟨c, _, hx_eq⟩ := eq_smul3_cross3_of_ortho hab hx_ne ha hb
  have hc_val : c = 1 / dot3 W (cross3 (lift3 a) (lift3 b)) := by
    have h1 : dot3 W x = c * dot3 W (cross3 (lift3 a) (lift3 b)) := by rw [hx_eq, dot3_smul3_right]
    rw [hWx] at h1
    exact eq_one_div_of_mul_eq_one_left h1.symm
  rw [hx_eq, hc_val]; rfl

/-! ### 2. 1D Affine Ordering Along `{ dot3 W x = 1, dot3 H x = 0 }` -/

theorem affine_mid_on_line_W {W H : Vec3} (hH_ne : H ≠ ⟨0, 0, 0⟩) (f : Fin 3 → Vec3)
    (hW : ∀ i, dot3 W (f i) = 1)
    (hH : ∀ i, dot3 H (f i) = 0)
    (hinj : Function.Injective f) :
    ∃ i₁ i₂ i₃ : Fin 3, i₂ ≠ i₁ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃ ∧
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ f i₂ = linComb3 (1 - t) (f i₁) t (f i₃) := by
  let d := cross3 W H
  have hd_ne : d ≠ ⟨0, 0, 0⟩ := by
    intro h0
    have heq := eq_smul3_of_cross3_eq_zero h0 hH_ne
    have h1 : dot3 W (f 0) = (dot3 W H / dot3 H H) * dot3 H (f 0) := by
      (conv_lhs => rw [heq]); rw [dot3_smul3_left]
    rw [hW 0, hH 0, mul_zero] at h1
    norm_num at h1
  have hdd : dot3 d d ≠ 0 := ne_of_gt (dot3_self_pos hd_ne)
  let diff0 : Fin 3 → Vec3 := fun i => linComb3 1 (f i) (-1) (f 0)
  let coord : Fin 3 → ℝ := fun i => dot3 (diff0 i) d / dot3 d d
  have hdiff_eq : ∀ i, f i = linComb3 1 (f 0) (coord i) d := by
    intro i
    have hW0 : dot3 W (diff0 i) = 0 := by
      dsimp [diff0]; rw [dot3_linComb3_right, hW i, hW 0]; ring
    have hH0 : dot3 H (diff0 i) = 0 := by
      dsimp [diff0]; rw [dot3_linComb3_right, hH i, hH 0]; ring
    have hcr : cross3 (diff0 i) d = ⟨0, 0, 0⟩ := by
      have : cross3 (diff0 i) d = linComb3 (dot3 H (diff0 i)) W (-dot3 W (diff0 i)) H := by
        ext <;> dsimp [d, cross3, dot3, linComb3] <;> ring
      rw [this, hW0, hH0]; ext <;> simp [linComb3]
    have heq := eq_smul3_of_cross3_eq_zero hcr hd_ne
    change diff0 i = smul3 (coord i) d at heq
    have hx := congrArg Vec3.x heq; have hy := congrArg Vec3.y heq; have hz := congrArg Vec3.z heq
    dsimp [diff0, linComb3, smul3] at hx hy hz
    ext <;> dsimp [linComb3] <;> linarith
  have hcoord_inj : Function.Injective coord := by
    intro i j hij
    apply hinj
    rw [hdiff_eq i, hdiff_eq j, hij]
  let π : Equiv.Perm (Fin 3) := Tuple.sort coord
  have hmono := Tuple.monotone_sort coord
  have h01 : π 0 ≠ π 1 := fun h => by have := π.injective h; omega
  have h12 : π 1 ≠ π 2 := fun h => by have := π.injective h; omega
  have h02 : π 0 ≠ π 2 := fun h => by have := π.injective h; omega
  have hlt01 : coord (π 0) < coord (π 1) :=
    lt_of_le_of_ne (hmono (show (0 : Fin 3) ≤ 1 by decide)) (fun h => h01 (hcoord_inj h))
  have hlt12 : coord (π 1) < coord (π 2) :=
    lt_of_le_of_ne (hmono (show (1 : Fin 3) ≤ 2 by decide)) (fun h => h12 (hcoord_inj h))
  let t : ℝ := (coord (π 1) - coord (π 0)) / (coord (π 2) - coord (π 0))
  have ht0 : 0 < t := div_pos (by linarith) (by linarith)
  have ht1 : t < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hden_ne : coord (π 2) - coord (π 0) ≠ 0 := ne_of_gt (by linarith)
  have htc : (1 - t) * coord (π 0) + t * coord (π 2) = coord (π 1) := by
    dsimp [t]
    have hmul : (coord (π 1) - coord (π 0)) / (coord (π 2) - coord (π 0)) *
        (coord (π 2) - coord (π 0)) = coord (π 1) - coord (π 0) := div_mul_cancel₀ _ hden_ne
    linear_combination hmul
  refine ⟨π 0, π 1, π 2, h01.symm, h12, h02, t, ht0, ht1, ?_⟩
  rw [hdiff_eq (π 0), hdiff_eq (π 1), hdiff_eq (π 2)]
  have hlin : linComb3 (1 - t) (linComb3 1 (f 0) (coord (π 0)) d)
      t (linComb3 1 (f 0) (coord (π 2)) d) =
      linComb3 1 (f 0) ((1 - t) * coord (π 0) + t * coord (π 2)) d := by
    ext <;> dsimp [linComb3] <;> ring
  rw [hlin, htc]

/-! ### 3. Step 1 of Felsner Lemma 5.7 in `Π_W` (Global Height Minimizer) -/

theorem lemma_5_7_step1_W {s : Finset ℝ²} {p : ℝ²} {W : Vec3}
    (hps : p ∈ s) (hncol : ¬ Collinear ℝ (s : Set ℝ²))
    (hW : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → dot3 W (cross3 (lift3 x) (lift3 y)) ≠ 0)
    (hno_ord_p : ∀ q ∈ s, q ≠ p → line[ℝ, p, q] ∉ ordinaryLines s) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ p ≠ a ∧ p ≠ b ∧
      dot3 (lift3 p) (cross3 (lift3 a) (lift3 b)) ≠ 0 ∧
      line[ℝ, a, b] ∈ ordinaryLines s ∧
      IsLineAttached s p line[ℝ, a, b] ∧
      (∀ c ∈ s, c ≠ a → 0 ≤ dot3 (lift3 c) (chartPt W a p) * dot3 (lift3 c) (chartPt W a b)) ∧
      (∀ c ∈ s, c ≠ b → 0 ≤ dot3 (lift3 c) (chartPt W b p) * dot3 (lift3 c) (chartPt W a b)) := by
  classical
  -- Show off-Hp pairs are nonempty because s is not collinear!
  let offPairs : Finset (ℝ² × ℝ²) := (s ×ˢ s).filter fun q =>
    q.1 ≠ q.2 ∧ dot3 (lift3 p) (cross3 (lift3 q.1) (lift3 q.2)) ≠ 0
  have hoff_ne : offPairs.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    -- Pick any u ∈ s \ {p} (exists since noncollinear => card >= 3!)
    have hex_u : ∃ u ∈ s, u ≠ p := by
      by_contra hall
      push Not at hall
      apply hncol
      have hsub : (s : Set ℝ²) ⊆ {p} := fun x hx => Set.mem_singleton_iff.mpr (hall x hx)
      exact (collinear_singleton ℝ p).subset hsub
    obtain ⟨u, hus, hup⟩ := hex_u
    apply hncol
    refine (collinear_iff_of_mem (Finset.mem_coe.mpr hps)).mpr ⟨u -ᵥ p, fun z hzs => ?_⟩
    by_cases hzp : z = p
    · exact ⟨0, by simp [hzp]⟩
    · by_cases hzu : z = u
      · exact ⟨1, by simp [hzu]⟩
      · have hnot : (u, z) ∉ offPairs := by rw [hemp]; exact Finset.notMem_empty _
        have hdet0 : dot3 (lift3 p) (cross3 (lift3 u) (lift3 z)) = 0 := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hus, hzs⟩, Ne.symm hzu, hne⟩)
        have hcr_eq : dot3 (lift3 z) (cross3 (lift3 p) (lift3 u)) = 0 := by
          dsimp [dot3, cross3] at hdet0 ⊢; linarith
        have hz_in : z ∈ line[ℝ, p, u] := (mem_line_iff_dot3_cross3_eq_zero hup.symm).mpr hcr_eq
        obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz_in
        exact ⟨t, by simpa [AffineMap.lineMap_apply] using ht.symm⟩
  let hfun : ℝ² × ℝ² → ℝ := fun q => |dot3 (lift3 p) (chartPt W q.1 q.2)|
  obtain ⟨⟨a, b⟩, hab_mem, hmin⟩ := Finset.exists_min_image offPairs hfun hoff_ne
  rcases Finset.mem_filter.mp hab_mem with ⟨hab_prod, hab, hp_ab_ne⟩
  rcases Finset.mem_product.mp hab_prod with ⟨has, hbs⟩
  dsimp at hab hp_ab_ne
  have hpa : p ≠ a := fun h => by subst h; exact hp_ab_ne (dot3_cross3_self_left _ _)
  have hpb : p ≠ b := fun h => by subst h; exact hp_ab_ne (dot3_cross3_self_right _ _)
  let xhat := chartPt W a b
  let va := chartPt W a p
  let vb := chartPt W b p
  have hW_xhat : dot3 W xhat = 1 := dot3_W_chartPt (hW a has b hbs hab)
  have hW_va : dot3 W va = 1 := dot3_W_chartPt (hW a has p hps hpa.symm)
  have hW_vb : dot3 W vb = 1 := dot3_W_chartPt (hW b hbs p hps hpb.symm)
  have hp_xhat_ne : dot3 (lift3 p) xhat ≠ 0 := by
    dsimp [xhat, chartPt]; rw [dot3_smul3_right]
    exact mul_ne_zero (one_div_ne_zero (hW a has b hbs hab)) hp_ab_ne
  have hp_xhat_pos : 0 < |dot3 (lift3 p) xhat| := abs_pos.mpr hp_xhat_ne
  -- Key minimality lemma: no c ≠ d in s can both vanish on linComb3 (1 - s) vk s xhat (0 < s < 1)
  -- when dot3 W vk = 1 and dot3 (lift3 p) vk = 0!
  have hno_seg : ∀ (c d : ℝ²) (vk : Vec3) (s0 : ℝ),
      c ∈ s → d ∈ s → c ≠ d →
      dot3 W vk = 1 → dot3 (lift3 p) vk = 0 →
      0 < s0 → s0 < 1 →
      dot3 (lift3 c) (linComb3 (1 - s0) vk s0 xhat) = 0 →
      dot3 (lift3 d) (linComb3 (1 - s0) vk s0 xhat) = 0 → False := by
    intro c d vk s0 hcs hds hcd hWvk hpvk hs0 hs1 hc0 hd0
    let x' := linComb3 (1 - s0) vk s0 xhat
    have hWx' : dot3 W x' = 1 := by
      dsimp [x']; rw [dot3_linComb3_right, hWvk, hW_xhat]; ring
    have hpx' : dot3 (lift3 p) x' = s0 * dot3 (lift3 p) xhat := by
      dsimp [x']; rw [dot3_linComb3_right, hpvk]; ring
    have hx'_eq : x' = chartPt W c d := eq_chartPt_of_ortho hcd (hW c hcs d hds hcd) hWx' hc0 hd0
    have hp_cd_ne : dot3 (lift3 p) (cross3 (lift3 c) (lift3 d)) ≠ 0 := by
      intro h0
      have : dot3 (lift3 p) (chartPt W c d) = 0 := by
        unfold chartPt; rw [dot3_smul3_right, h0, mul_zero]
      rw [← hx'_eq, hpx'] at this
      exact mul_ne_zero (ne_of_gt hs0) hp_xhat_ne this
    have hcd_in : (c, d) ∈ offPairs :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hcs, hds⟩, hcd, hp_cd_ne⟩
    have hle := hmin (c, d) hcd_in
    dsimp [hfun] at hle
    rw [← hx'_eq, hpx', abs_mul, abs_of_pos hs0] at hle
    nlinarith
  -- Side vertex-freeness of (va, xhat) and (vb, xhat) follows immediately!
  have hside_a : ∀ c ∈ s, c ≠ a → 0 ≤ dot3 (lift3 c) va * dot3 (lift3 c) xhat := by
    intro c hcs hca
    by_contra hneg
    have hlt : dot3 (lift3 c) va * dot3 (lift3 c) xhat < 0 := lt_of_not_ge hneg
    have hc_va_ne : dot3 (lift3 c) va ≠ 0 := fun h0 => by rw [h0, zero_mul] at hlt; exact lt_irrefl 0 hlt
    have hc_xh_ne : dot3 (lift3 c) xhat ≠ 0 := fun h0 => by rw [h0, mul_zero] at hlt; exact lt_irrefl 0 hlt
    let A0 := |dot3 (lift3 c) xhat|
    let B0 := |dot3 (lift3 c) va|
    have hA0 : 0 < A0 := abs_pos.mpr hc_xh_ne
    have hB0 : 0 < B0 := abs_pos.mpr hc_va_ne
    let s0 := B0 / (A0 + B0)
    have hs0 : 0 < s0 := div_pos hB0 (by linarith)
    have hs1 : s0 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h1s0 : 1 - s0 = A0 / (A0 + B0) := by
      dsimp [s0]; have hne : A0 + B0 ≠ 0 := ne_of_gt (by linarith)
      rw [sub_eq_iff_eq_add, ← add_div, div_self hne]
    have hc0 : dot3 (lift3 c) (linComb3 (1 - s0) va s0 xhat) = 0 := by
      rw [dot3_linComb3_right, h1s0]; dsimp [s0, A0, B0]
      rcases lt_trichotomy (dot3 (lift3 c) va) 0 with hn | hz | hp
      · have hp' : 0 < dot3 (lift3 c) xhat := by nlinarith
        rw [abs_of_pos hp', abs_of_neg hn]; ring
      · exact (hc_va_ne hz).elim
      · have hn' : dot3 (lift3 c) xhat < 0 := by nlinarith
        rw [abs_of_neg hn', abs_of_pos hp]; ring
    have ha0 : dot3 (lift3 a) (linComb3 (1 - s0) va s0 xhat) = 0 := by
      rw [dot3_linComb3_right, dot3_lift3_left_chartPt, dot3_lift3_left_chartPt]; ring
    exact hno_seg c a va s0 hcs has hca hW_va (dot3_lift3_right_chartPt W a p) hs0 hs1 hc0 ha0
  have hside_b : ∀ c ∈ s, c ≠ b → 0 ≤ dot3 (lift3 c) vb * dot3 (lift3 c) xhat := by
    intro c hcs hcb
    by_contra hneg
    have hlt : dot3 (lift3 c) vb * dot3 (lift3 c) xhat < 0 := lt_of_not_ge hneg
    have hc_vb_ne : dot3 (lift3 c) vb ≠ 0 := fun h0 => by rw [h0, zero_mul] at hlt; exact lt_irrefl 0 hlt
    have hc_xh_ne : dot3 (lift3 c) xhat ≠ 0 := fun h0 => by rw [h0, mul_zero] at hlt; exact lt_irrefl 0 hlt
    let A0 := |dot3 (lift3 c) xhat|
    let B0 := |dot3 (lift3 c) vb|
    have hA0 : 0 < A0 := abs_pos.mpr hc_xh_ne
    have hB0 : 0 < B0 := abs_pos.mpr hc_vb_ne
    let s0 := B0 / (A0 + B0)
    have hs0 : 0 < s0 := div_pos hB0 (by linarith)
    have hs1 : s0 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h1s0 : 1 - s0 = A0 / (A0 + B0) := by
      dsimp [s0]; have hne : A0 + B0 ≠ 0 := ne_of_gt (by linarith)
      rw [sub_eq_iff_eq_add, ← add_div, div_self hne]
    have hc0 : dot3 (lift3 c) (linComb3 (1 - s0) vb s0 xhat) = 0 := by
      rw [dot3_linComb3_right, h1s0]; dsimp [s0, A0, B0]
      rcases lt_trichotomy (dot3 (lift3 c) vb) 0 with hn | hz | hp
      · have hp' : 0 < dot3 (lift3 c) xhat := by nlinarith
        rw [abs_of_pos hp', abs_of_neg hn]; ring
      · exact (hc_vb_ne hz).elim
      · have hn' : dot3 (lift3 c) xhat < 0 := by nlinarith
        rw [abs_of_neg hn', abs_of_pos hp]; ring
    have hb0 : dot3 (lift3 b) (linComb3 (1 - s0) vb s0 xhat) = 0 := by
      rw [dot3_linComb3_right, dot3_lift3_left_chartPt, dot3_lift3_right_chartPt]; ring
    exact hno_seg c b vb s0 hcs hbs hcb hW_vb (dot3_lift3_right_chartPt W b p) hs0 hs1 hc0 hb0
  -- Prove (a, b) is ordinary!
  have hord : ∀ t ∈ s, t ≠ a → t ≠ b → dot3 (lift3 t) (cross3 (lift3 a) (lift3 b)) ≠ 0 := by
    intro k hks hka hkb hk0
    exfalso
    have hkp : k ≠ p := fun h => by subst h; exact hp_ab_ne hk0
    have hkxhat : dot3 (lift3 k) xhat = 0 := by
      dsimp [xhat, chartPt]; rw [dot3_smul3_right, hk0, mul_zero]
    let vk := chartPt W k p
    let pts : Fin 3 → ℝ² := ![a, b, k]
    let vecs : Fin 3 → Vec3 := ![va, vb, vk]
    have hpts_s : ∀ i, pts i ∈ s := by intro i; fin_cases i <;> assumption
    have hpts_ne_p : ∀ i, pts i ≠ p := by
      intro i; fin_cases i
      · exact hpa.symm
      · exact hpb.symm
      · exact hkp
    have hpts_inj : Function.Injective pts := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [pts] at hij <;> try rfl
      · exact (hab hij).elim
      · exact (hka hij.symm).elim
      · exact (hab hij.symm).elim
      · exact (hkb hij.symm).elim
      · exact (hka hij).elim
      · exact (hkb hij).elim
    have hvecs_W : ∀ i, dot3 W (vecs i) = 1 := by
      intro i; fin_cases i
      · exact hW_va
      · exact hW_vb
      · exact dot3_W_chartPt (hW k hks p hps hkp)
    have hvecs_p : ∀ i, dot3 (lift3 p) (vecs i) = 0 := by
      intro i; fin_cases i <;> exact dot3_lift3_right_chartPt W _ p
    have hvecs_pt : ∀ i, dot3 (lift3 (pts i)) (vecs i) = 0 := by
      intro i; fin_cases i <;> exact dot3_lift3_left_chartPt W _ p
    have hpts_xh : ∀ i, dot3 (lift3 (pts i)) xhat = 0 := by
      intro i; fin_cases i
      · exact dot3_lift3_left_chartPt W a b
      · exact dot3_lift3_right_chartPt W a b
      · exact hkxhat
    have hvecs_inj : Function.Injective vecs := by
      intro i j hij
      have hj_vi : dot3 (lift3 (pts j)) (vecs i) = 0 := by rw [hij]; exact hvecs_pt j
      have hvixh : cross3 (vecs i) xhat ≠ ⟨0, 0, 0⟩ := by
        intro hcr
        have hx_ne : xhat ≠ ⟨0, 0, 0⟩ := fun h0 => by rw [h0] at hW_xhat; simp [dot3] at hW_xhat
        have heq := eq_smul3_of_cross3_eq_zero hcr hx_ne
        have hp0 : dot3 (lift3 p) (vecs i) =
            (dot3 (vecs i) xhat / dot3 xhat xhat) * dot3 (lift3 p) xhat := by
          (conv_lhs => rw [heq]); rw [dot3_smul3_right]
        rw [hvecs_p i] at hp0
        rcases mul_eq_zero.mp hp0.symm with hdiv0 | hpx0
        · rw [hdiv0] at heq
          have : vecs i = ⟨0, 0, 0⟩ := by rw [heq]; ext <;> simp [smul3]
          have h1 := hvecs_W i; rw [this] at h1; simp [dot3] at h1
        · exact hp_xhat_ne hpx0
      exact hpts_inj (eq_of_lift3_ortho_pair hvixh (hvecs_pt i) (hpts_xh i) hj_vi (hpts_xh j))
    have hp_nz : lift3 p ≠ ⟨0, 0, 0⟩ := fun h0 => by
      have := congrArg Vec3.z h0; simp [lift3] at this
    obtain ⟨i₁, i₂, i₃, hi21, hi23, _hi13, t, ht0, ht1, hmid_eq⟩ :=
      affine_mid_on_line_W hp_nz vecs hvecs_W hvecs_p hvecs_inj
    -- Since line[ℝ, p, pts i₂] ∉ ordinaryLines s, extract z' ∈ s \ {p, pts i₂} on line[ℝ, p, pts i₂]!
    have hex_z' : ∃ z' ∈ s, z' ≠ p ∧ z' ≠ pts i₂ ∧ z' ∈ line[ℝ, p, pts i₂] := by
      by_contra hno
      push Not at hno
      apply hno_ord_p (pts i₂) (hpts_s i₂) (hpts_ne_p i₂)
      unfold ordinaryLines
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product]
      refine ⟨⟨(p, pts i₂), ⟨⟨hps, hpts_s i₂⟩, (hpts_ne_p i₂).symm⟩, rfl⟩, ?_⟩
      have hfilt : (s.filter fun z => z ∈ line[ℝ, p, pts i₂]) = {p, pts i₂} := by
        ext z; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzs, hz_mem⟩
          by_cases hzp : z = p
          · exact Or.inl hzp
          · by_cases hzm : z = pts i₂
            · exact Or.inr hzm
            · exact (hno z hzs hzp hzm hz_mem).elim
        · rintro (hz1 | hz2)
          · rw [hz1]; exact ⟨hps, left_mem_affineSpan_pair ℝ p (pts i₂)⟩
          · rw [hz2]; exact ⟨hpts_s i₂, right_mem_affineSpan_pair ℝ p (pts i₂)⟩
      rw [hfilt, Finset.card_pair (hpts_ne_p i₂).symm]
    obtain ⟨z', hz's, hz'p, hz'm, hz'_line⟩ := hex_z'
    have hz'_cr0 : dot3 (lift3 z') (cross3 (lift3 p) (lift3 (pts i₂))) = 0 :=
      (mem_line_iff_dot3_cross3_eq_zero (hpts_ne_p i₂).symm).mp hz'_line
    have hz'_vi2 : dot3 (lift3 z') (vecs i₂) = 0 := by
      have hvi2_eq : vecs i₂ = chartPt W (pts i₂) p := by fin_cases i₂ <;> rfl
      rw [hvi2_eq, chartPt_comm]; unfold chartPt
      rw [dot3_smul3_right, hz'_cr0, mul_zero]
    have hz'_xh : dot3 (lift3 z') xhat ≠ 0 := by
      intro h0
      have hvixh : cross3 (vecs i₂) xhat ≠ ⟨0, 0, 0⟩ := by
        intro hcr
        have hx_ne : xhat ≠ ⟨0, 0, 0⟩ := fun h => by rw [h] at hW_xhat; simp [dot3] at hW_xhat
        have heq := eq_smul3_of_cross3_eq_zero hcr hx_ne
        have hp0 : dot3 (lift3 p) (vecs i₂) =
            (dot3 (vecs i₂) xhat / dot3 xhat xhat) * dot3 (lift3 p) xhat := by
          (conv_lhs => rw [heq]); rw [dot3_smul3_right]
        rw [hvecs_p i₂] at hp0
        rcases mul_eq_zero.mp hp0.symm with hdiv0 | hpx0
        · rw [hdiv0] at heq
          have : vecs i₂ = ⟨0, 0, 0⟩ := by rw [heq]; ext <;> simp [smul3]
          have h1 := hvecs_W i₂; rw [this] at h1; simp [dot3] at h1
        · exact hp_xhat_ne hpx0
      exact hz'm (eq_of_lift3_ortho_pair hvixh hz'_vi2 h0 (hvecs_pt i₂) (hpts_xh i₂))
    have hz'_v1 : dot3 (lift3 z') (vecs i₁) ≠ 0 := by
      intro h0
      have hcr12 : cross3 (vecs i₁) (vecs i₂) ≠ ⟨0, 0, 0⟩ := by
        intro hcr
        have hv2_ne : vecs i₂ ≠ ⟨0, 0, 0⟩ := fun h => by
          have h1 := hvecs_W i₂; rw [h] at h1; simp [dot3] at h1
        have heq := eq_smul3_of_cross3_eq_zero hcr hv2_ne
        have hW1 : dot3 W (vecs i₁) = (dot3 (vecs i₁) (vecs i₂) / dot3 (vecs i₂) (vecs i₂)) * dot3 W (vecs i₂) := by
          (conv_lhs => rw [heq]); rw [dot3_smul3_right]
        rw [hvecs_W i₁, hvecs_W i₂, mul_one] at hW1
        rw [← hW1] at heq
        have : vecs i₁ = vecs i₂ := by rw [heq]; ext <;> simp [smul3]
        exact hi21.symm (hvecs_inj this)
      exact hz'p (eq_of_lift3_ortho_pair hcr12 h0 hz'_vi2 (hvecs_p i₁) (hvecs_p i₂))
    -- Opposite signs of dot3 (lift3 z') on vecs i₁ and vecs i₃:
    have hlin_mid : dot3 (lift3 z') (vecs i₂) =
        (1 - t) * dot3 (lift3 z') (vecs i₁) + t * dot3 (lift3 z') (vecs i₃) := by
      rw [hmid_eq, dot3_linComb3_right]
    have hopp13 : dot3 (lift3 z') (vecs i₁) * dot3 (lift3 z') (vecs i₃) < 0 := by
      rw [hz'_vi2] at hlin_mid
      have hrel : t * (dot3 (lift3 z') (vecs i₁) * dot3 (lift3 z') (vecs i₃)) =
          -(1 - t) * (dot3 (lift3 z') (vecs i₁)) ^ 2 := by
        linear_combination -dot3 (lift3 z') (vecs i₁) * hlin_mid
      have hsq : 0 < (dot3 (lift3 z') (vecs i₁)) ^ 2 := sq_pos_of_ne_zero hz'_v1
      nlinarith
    have hchoice : dot3 (lift3 z') (vecs i₁) * dot3 (lift3 z') xhat < 0 ∨
        dot3 (lift3 z') (vecs i₃) * dot3 (lift3 z') xhat < 0 := by
      rcases lt_trichotomy (dot3 (lift3 z') xhat) 0 with hxn | hxz | hxp
      · rcases lt_trichotomy (dot3 (lift3 z') (vecs i₁)) 0 with h1n | h1z | h1p
        · right; have : 0 < dot3 (lift3 z') (vecs i₃) := by nlinarith
          nlinarith
        · exact (hz'_v1 h1z).elim
        · left; nlinarith
      · exact (hz'_xh hxz).elim
      · rcases lt_trichotomy (dot3 (lift3 z') (vecs i₁)) 0 with h1n | h1z | h1p
        · left; nlinarith
        · exact (hz'_v1 h1z).elim
        · right; have : dot3 (lift3 z') (vecs i₃) < 0 := by nlinarith
          nlinarith
    have hhit : ∀ j : Fin 3, dot3 (lift3 z') (vecs j) * dot3 (lift3 z') xhat < 0 → False := by
      intro j hneg
      have hzj_ne : dot3 (lift3 z') (vecs j) ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hneg; exact lt_irrefl 0 hneg
      let A0 := |dot3 (lift3 z') xhat|
      let B0 := |dot3 (lift3 z') (vecs j)|
      have hA0 : 0 < A0 := abs_pos.mpr hz'_xh
      have hB0 : 0 < B0 := abs_pos.mpr hzj_ne
      let s0 := B0 / (A0 + B0)
      have hs0 : 0 < s0 := div_pos hB0 (by linarith)
      have hs1 : s0 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have h1s0 : 1 - s0 = A0 / (A0 + B0) := by
        dsimp [s0]; have hne : A0 + B0 ≠ 0 := ne_of_gt (by linarith)
        rw [sub_eq_iff_eq_add, ← add_div, div_self hne]
      have hz0 : dot3 (lift3 z') (linComb3 (1 - s0) (vecs j) s0 xhat) = 0 := by
        rw [dot3_linComb3_right, h1s0]; dsimp [s0, A0, B0]
        rcases lt_trichotomy (dot3 (lift3 z') (vecs j)) 0 with hn | hz | hp
        · have hp' : 0 < dot3 (lift3 z') xhat := by nlinarith
          rw [abs_of_pos hp', abs_of_neg hn]; ring
        · exact (hzj_ne hz).elim
        · have hn' : dot3 (lift3 z') xhat < 0 := by nlinarith
          rw [abs_of_neg hn', abs_of_pos hp]; ring
      have hpt0 : dot3 (lift3 (pts j)) (linComb3 (1 - s0) (vecs j) s0 xhat) = 0 := by
        rw [dot3_linComb3_right, hvecs_pt j, hpts_xh j]; ring
      have hzj_pt : z' ≠ pts j := fun h => by subst h; exact hzj_ne (hvecs_pt j)
      exact hno_seg z' (pts j) (vecs j) s0 hz's (hpts_s j) hzj_pt (hvecs_W j) (hvecs_p j) hs0 hs1 hz0 hpt0
    rcases hchoice with h1 | h3
    · exact hhit i₁ h1
    · exact hhit i₃ h3
  -- Prove line[ℝ, a, b] ∈ ordinaryLines s and IsLineAttached s p line[ℝ, a, b]!
  have hline_ord : line[ℝ, a, b] ∈ ordinaryLines s := by
    unfold ordinaryLines
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product]
    refine ⟨⟨(a, b), ⟨⟨has, hbs⟩, hab⟩, rfl⟩, ?_⟩
    have hfilt : (s.filter fun t => t ∈ line[ℝ, a, b]) = {a, b} := by
      ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hts, ht_mem⟩
        by_cases hta : t = a
        · exact Or.inl hta
        · by_cases htb : t = b
          · exact Or.inr htb
          · exact (hord t hts hta htb ((mem_line_iff_dot3_cross3_eq_zero hab).mp ht_mem)).elim
      · rintro (ht1 | ht2)
        · rw [ht1]; exact ⟨has, left_mem_affineSpan_pair ℝ a b⟩
        · rw [ht2]; exact ⟨hbs, right_mem_affineSpan_pair ℝ a b⟩
    rw [hfilt, Finset.card_pair hab]
  have hatt : IsLineAttached s p line[ℝ, a, b] := by
    refine isLineAttached_of_ray_nonneg has hbs hps hab hpa hpb hord
      (one_div_ne_zero (hW a has b hbs hab)) rfl
      (one_div_ne_zero (hW a has p hps hpa.symm)) rfl
      (one_div_ne_zero (hW b hbs p hps hpb.symm)) rfl
      fun t hts hta htb _htp => ?_
    let ut := orientPos (lift3 t) xhat
    have htx_ne : dot3 (lift3 t) xhat ≠ 0 := by
      dsimp [xhat, chartPt]; rw [dot3_smul3_right]
      exact mul_ne_zero (one_div_ne_zero (hW a has b hbs hab)) (hord t hts hta htb)
    have hut_pos : 0 < dot3 ut xhat := dot3_orientPos_pos htx_ne
    obtain ⟨σt, hσt_pm, hut_eq⟩ := orientPos_eq_smul3 (lift3 t) xhat
    have hσt_sq : σt * σt = 1 := by rcases hσt_pm with rfl | rfl <;> norm_num
    constructor
    · have hsa := hside_a t hts hta
      have hmul : 0 ≤ (σt * σt) * (dot3 (lift3 t) va * dot3 (lift3 t) xhat) := by
        rw [hσt_sq, one_mul]; exact hsa
      have heq : (σt * σt) * (dot3 (lift3 t) va * dot3 (lift3 t) xhat) =
          dot3 ut va * dot3 ut xhat := by
        dsimp only [ut]; rw [hut_eq, dot3_smul3_left, dot3_smul3_left]; ring
      rw [heq] at hmul
      exact nonneg_of_mul_nonneg_left hmul hut_pos
    · have hsb := hside_b t hts htb
      have hmul : 0 ≤ (σt * σt) * (dot3 (lift3 t) vb * dot3 (lift3 t) xhat) := by
        rw [hσt_sq, one_mul]; exact hsb
      have heq : (σt * σt) * (dot3 (lift3 t) vb * dot3 (lift3 t) xhat) =
          dot3 ut vb * dot3 ut xhat := by
        dsimp only [ut]; rw [hut_eq, dot3_smul3_left, dot3_smul3_left]; ring
      rw [heq] at hmul
      exact nonneg_of_mul_nonneg_left hmul hut_pos
  exact ⟨a, has, b, hbs, hab, hpa, hpb, hp_ab_ne, hline_ord, hatt, hside_a, hside_b⟩

end Erdos210
