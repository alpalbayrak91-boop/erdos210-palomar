/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos210.Defs
public import Erdos210.KellyMoserCore
public import Erdos210.DegenerateLines
public import Erdos210.ConeGlue
public import Erdos210.ConeBasis
public import Erdos210.ConeSideFree
public import Erdos210.ConeLemma56
public import Erdos210.ChartW

@[expose] public section

/-!
# Erdős Problem 210: Felsner Lemmas 5.7 & 5.8 and Complete Proof of `3n/7`, `parts.i`, `parts.ii`

Completes the projective/cone double-counting proof of Kelly and Moser (`3n/7`, 1958) for all
finite noncollinear configurations `s ⊆ ℝ²`:

1. **`lemma_5_7_row` (`0` ordinary lines through `p`):**
   Produces `3` distinct ordinary lines attached to `p` (`L₀` from `lemma_5_7_step1_W`, plus `L₁`
   and `L₂` from `lemma_5_6_cone` on opposite quadrants `(-M, N, γ)` and `(M, -N, γ)`), giving
   `6 ≤ 3 * 0 + 2 * 3`.
2. **`lemma_5_8_row` (`1` ordinary line through `p`):**
   Finds a vertex-free edge `(pv, rv)` along the unique ordinary dual line `M = H_{q₀}` in `Π_W`,
   splits on whether one or both projective base intervals `I₁, I₂` contain further pencil vertices
   of `H_p`, and applies `lemma_5_6_cone` twice (`(T₁, T₂)` or `(T₁, T₃)`) to obtain `2` distinct
   ordinary lines attached to `p`, giving `6 ≤ 3 * 1 + 2 * 2 = 7`.
3. **`kelly_moser_point_set`, `lower_bound_proof`, `parts_i_proof`, `parts_ii_proof`:**
   Combines `pencil_dichotomy`, `kelly_moser_of_two_lines_through_point`, `line_attached_le_four`,
   and `kelly_moser_double_count` to prove `3 * s.card ≤ 7 * (ordinaryLines s).card` unconditionally
   and derive all three target declarations in `Challenge.lean`.
-/

namespace Erdos210

open EuclideanGeometry Filter Asymptotics
open scoped BigOperators Classical

/-! ### 1. Reusable Helpers: Extreme Ray Positive Scaling, Non-Ordinary Pencils & Line Equality -/

/-- If `v` has `0 < dot3 α v`, `dot3 β v = 0`, `dot3 γ v = 0`, then `v` is a positive scalar
multiple of `coneE1 α β γ`. -/
lemma eq_pos_smul_coneE1 {α β γ v : Vec3} (hdet : dot3 γ (cross3 α β) ≠ 0)
    (hα : 0 < dot3 α v) (hβ : dot3 β v = 0) (hγ : dot3 γ v = 0) :
    ∃ c : ℝ, 0 < c ∧ v = smul3 c (coneE1 α β γ) := by
  have hd1 : 0 < dot3 α (coneE1 α β γ) := (coneE1_props hdet).1
  refine ⟨dot3 α v / dot3 α (coneE1 α β γ), div_pos hα hd1, ?_⟩
  have hdec := vec3_decomp_cone hdet v
  rw [hβ, hγ, zero_div, zero_div] at hdec
  conv_lhs => rw [hdec]
  ext <;> dsimp [linComb3, smul3] <;> ring

lemma eq_pos_smul_coneE2 {α β γ v : Vec3} (hdet : dot3 γ (cross3 α β) ≠ 0)
    (hα : dot3 α v = 0) (hβ : 0 < dot3 β v) (hγ : dot3 γ v = 0) :
    ∃ c : ℝ, 0 < c ∧ v = smul3 c (coneE2 α β γ) := by
  have hd2 : 0 < dot3 β (coneE2 α β γ) := (coneE2_props hdet).2.1
  refine ⟨dot3 β v / dot3 β (coneE2 α β γ), div_pos hβ hd2, ?_⟩
  have hdec := vec3_decomp_cone hdet v
  rw [hα, hγ, zero_div, zero_div] at hdec
  conv_lhs => rw [hdec]
  ext <;> dsimp [linComb3, smul3] <;> ring

lemma eq_pos_smul_coneE3 {α β γ v : Vec3} (hdet : dot3 γ (cross3 α β) ≠ 0)
    (hα : dot3 α v = 0) (hβ : dot3 β v = 0) (hγ : 0 < dot3 γ v) :
    ∃ c : ℝ, 0 < c ∧ v = smul3 c (coneE3 α β γ) := by
  have hd3 : 0 < dot3 γ (coneE3 α β γ) := (coneE3_props hdet).2.2
  refine ⟨dot3 γ v / dot3 γ (coneE3 α β γ), div_pos hγ hd3, ?_⟩
  have hdec := vec3_decomp_cone hdet v
  rw [hα, hβ, zero_div, zero_div] at hdec
  conv_lhs => rw [hdec]
  ext <;> dsimp [linComb3, smul3] <;> ring

/-- If `line[ℝ, p, z] ∉ ordinaryLines s` (`p, z ∈ s`, `z ≠ p`), there is a 3rd point `z' ∈ s \ {p, z}`
on `line[ℝ, p, z]`. -/
lemma exists_third_on_nonordinary {s : Finset ℝ²} {p z : ℝ²}
    (hps : p ∈ s) (hzs : z ∈ s) (hzp : z ≠ p)
    (hnot : line[ℝ, p, z] ∉ ordinaryLines s) :
    ∃ z' ∈ s, z' ≠ p ∧ z' ≠ z ∧ dot3 (lift3 z') (cross3 (lift3 p) (lift3 z)) = 0 := by
  classical
  by_contra hno
  push Not at hno
  apply hnot
  unfold ordinaryLines
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product]
  refine ⟨⟨(p, z), ⟨⟨hps, hzs⟩, hzp.symm⟩, rfl⟩, ?_⟩
  have hfilt : (s.filter fun t => t ∈ line[ℝ, p, z]) = {p, z} := by
    ext t; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hts, ht_mem⟩
      by_cases htp : t = p
      · exact Or.inl htp
      · by_cases htz : t = z
        · exact Or.inr htz
        · exfalso
          exact hno t hts htp htz ((mem_line_iff_dot3_cross3_eq_zero hzp.symm).mp ht_mem)
    · rintro (ht1 | ht2)
      · rw [ht1]; exact ⟨hps, left_mem_affineSpan_pair ℝ p z⟩
      · rw [ht2]; exact ⟨hzs, right_mem_affineSpan_pair ℝ p z⟩
  rw [hfilt, Finset.card_pair hzp.symm]

/-- If `3 ≤ (pencilLines s p).card` and `a, b ∈ s`, there exists `z ∈ s \ {p}` with
`line[ℝ, p, z] ≠ line[ℝ, p, a]` and `line[ℝ, p, z] ≠ line[ℝ, p, b]`. -/
lemma exists_third_pencil_point {s : Finset ℝ²} {p a b : ℝ²}
    (hpencil : 3 ≤ (pencilLines s p).card) :
    ∃ z ∈ s, z ≠ p ∧ line[ℝ, p, z] ≠ line[ℝ, p, a] ∧ line[ℝ, p, z] ≠ line[ℝ, p, b] := by
  classical
  let pairL : Finset (AffineSubspace ℝ ℝ²) := {line[ℝ, p, a], line[ℝ, p, b]}
  have hcard_le : pairL.card ≤ 2 := Finset.card_le_two
  have hlt : pairL.card < (pencilLines s p).card := by omega
  obtain ⟨L, hL_pen, hL_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  unfold pencilLines at hL_pen
  obtain ⟨z, hz_er, rfl⟩ := Finset.mem_image.mp hL_pen
  rcases Finset.mem_erase.mp hz_er with ⟨hzp, hzs⟩
  simp only [pairL, Finset.mem_insert, Finset.mem_singleton, not_or] at hL_not
  exact ⟨z, hzs, hzp, hL_not.1, hL_not.2⟩

/-- If two ordinary lines `line[ℝ, u₁, w₁] = line[ℝ, u₂, w₂]` of `s` coincide (`uᵢ, wᵢ ∈ s`, `uᵢ ≠ wᵢ`),
then `{u₁, w₁} = {u₂, w₂}` and their `γ`-oriented dual vertices are equal! -/
lemma orientPos_eq_of_ordinary_line_eq {s : Finset ℝ²} {u₁ w₁ u₂ w₂ : ℝ²} {γ : Vec3}
    (hu₁ : u₁ ∈ s) (hw₁ : w₁ ∈ s) (huw₁ : u₁ ≠ w₁)
    (hu₂ : u₂ ∈ s) (hw₂ : w₂ ∈ s) (huw₂ : u₂ ≠ w₂)
    (hord₁ : line[ℝ, u₁, w₁] ∈ ordinaryLines s)
    (hγ1 : dot3 γ (cross3 (lift3 u₁) (lift3 w₁)) ≠ 0)
    (heq : line[ℝ, u₁, w₁] = line[ℝ, u₂, w₂]) :
    orientPos (cross3 (lift3 u₁) (lift3 w₁)) γ =
      orientPos (cross3 (lift3 u₂) (lift3 w₂)) γ := by
  classical
  have hL' : line[ℝ, u₁, w₁] ∈ (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image fun p => line[ℝ, p.1, p.2]).filter
      fun L => (s.filter fun p => p ∈ L).card = 2 := by
    simpa [ordinaryLines] using hord₁
  have hcard2 : (s.filter fun p => p ∈ line[ℝ, u₁, w₁]).card = 2 := (Finset.mem_filter.mp hL').2
  have hsub : ({u₁, w₁} : Finset ℝ²) ⊆ s.filter (fun p => p ∈ line[ℝ, u₁, w₁]) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hxu | hxw
    · rw [hxu]; exact Finset.mem_filter.mpr ⟨hu₁, left_mem_affineSpan_pair ℝ u₁ w₁⟩
    · rw [Finset.mem_singleton.mp hxw]
      exact Finset.mem_filter.mpr ⟨hw₁, right_mem_affineSpan_pair ℝ u₁ w₁⟩
  have hfilt : s.filter (fun p => p ∈ line[ℝ, u₁, w₁]) = {u₁, w₁} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, Finset.card_pair huw₁])).symm
  have hu2_in : u₂ ∈ ({u₁, w₁} : Finset ℝ²) := by
    rw [← hfilt]; exact Finset.mem_filter.mpr ⟨hu₂, heq ▸ left_mem_affineSpan_pair ℝ u₂ w₂⟩
  have hw2_in : w₂ ∈ ({u₁, w₁} : Finset ℝ²) := by
    rw [← hfilt]; exact Finset.mem_filter.mpr ⟨hw₂, heq ▸ right_mem_affineSpan_pair ℝ u₂ w₂⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu2_in hw2_in
  rcases hu2_in with h1 | h2 <;> rcases hw2_in with h3 | h4
  · exact (huw₂ (h1.trans h3.symm)).elim
  · rw [h1, h4]
  · rw [h2, h3]
    have hanti : cross3 (lift3 w₁) (lift3 u₁) = smul3 (-1) (cross3 (lift3 u₁) (lift3 w₁)) := by
      ext <;> dsimp [cross3, smul3] <;> ring
    unfold orientPos
    rw [hanti, dot3_smul3_left]
    have hγ1' : dot3 (cross3 (lift3 u₁) (lift3 w₁)) γ ≠ 0 := by rw [dot3_comm]; exact hγ1
    by_cases hp : 0 < dot3 (cross3 (lift3 u₁) (lift3 w₁)) γ
    · have hn : ¬ (0 < -1 * dot3 (cross3 (lift3 u₁) (lift3 w₁)) γ) := by linarith
      simp only [hp, hn, ↓reduceIte]; ext <;> dsimp [smul3] <;> ring
    · have hlt : dot3 (cross3 (lift3 u₁) (lift3 w₁)) γ < 0 := lt_of_le_of_ne (le_of_not_gt hp) hγ1'
      have hp' : 0 < -1 * dot3 (cross3 (lift3 u₁) (lift3 w₁)) γ := by linarith
      simp only [hp, hp', ↓reduceIte]
  · exact (huw₂ (h2.trans h4.symm)).elim

/-! ### 2. Felsner Lemma 5.7 (`0` Ordinary Lines Through `p` ⇒ `≥ 3` Attached Ordinary Lines) -/

theorem lemma_5_7_row {s : Finset ℝ²} {p : ℝ²}
    (hps : p ∈ s) (hncol : ¬ Collinear ℝ (s : Set ℝ²))
    (hpencil : 3 ≤ (pencilLines s p).card)
    (hinc0 : ((ordinaryLines s).filter (fun L => p ∈ L)).card = 0) :
    3 ≤ ((ordinaryLines s).filter (fun L => IsLineAttached s p L)).card := by
  have hno_ord_p : ∀ q ∈ s, q ≠ p → line[ℝ, p, q] ∉ ordinaryLines s := by
    intro q _ _ hord
    have hmem : line[ℝ, p, q] ∈ (ordinaryLines s).filter (fun L => p ∈ L) :=
      Finset.mem_filter.mpr ⟨hord, left_mem_affineSpan_pair ℝ p q⟩
    have hpos : 0 < ((ordinaryLines s).filter (fun L => p ∈ L)).card := Finset.card_pos.mpr ⟨_, hmem⟩
    omega
  obtain ⟨W, hW⟩ := exists_generic_W s
  obtain ⟨a, has, b, hbs, hab, hpa, hpb, hp_ab_ne, hL0_ord, hL0_att, hside_a, hside_b⟩ :=
    lemma_5_7_step1_W hps hncol hW hno_ord_p
  let xhat := chartPt W a b
  let va := chartPt W a p
  let vb := chartPt W b p
  have hW_xhat : dot3 W xhat = 1 := dot3_W_chartPt (hW a has b hbs hab)
  have hW_va : dot3 W va = 1 := dot3_W_chartPt (hW a has p hps hpa.symm)
  have hW_vb : dot3 W vb = 1 := dot3_W_chartPt (hW b hbs p hps hpb.symm)
  have hp_xhat_ne : dot3 (lift3 p) xhat ≠ 0 := by
    dsimp [xhat, chartPt]; rw [dot3_smul3_right]
    exact mul_ne_zero (one_div_ne_zero (hW a has b hbs hab)) hp_ab_ne
  have ha_vb_ne : dot3 (lift3 a) vb ≠ 0 := by
    dsimp [vb, chartPt]; rw [dot3_smul3_right]
    have : dot3 (lift3 a) (cross3 (lift3 b) (lift3 p)) = dot3 (lift3 p) (cross3 (lift3 a) (lift3 b)) := by
      dsimp [dot3, cross3]; ring
    rw [this]; exact mul_ne_zero (one_div_ne_zero (hW b hbs p hps hpb.symm)) hp_ab_ne
  have hb_va_ne : dot3 (lift3 b) va ≠ 0 := by
    dsimp [va, chartPt]; rw [dot3_smul3_right]
    have : dot3 (lift3 b) (cross3 (lift3 a) (lift3 p)) = -dot3 (lift3 p) (cross3 (lift3 a) (lift3 b)) := by
      dsimp [dot3, cross3]; ring
    rw [this]; exact mul_ne_zero (one_div_ne_zero (hW a has p hps hpa.symm)) (neg_ne_zero.mpr hp_ab_ne)
  let sp : Bool := decide (0 < dot3 (lift3 p) xhat)
  let sa : Bool := decide (0 < dot3 (lift3 a) vb)
  let sb : Bool := decide (0 < dot3 (lift3 b) va)
  let γ := smul3 (sgnR sp) (lift3 p)
  let M := smul3 (sgnR sa) (lift3 a)
  let N := smul3 (sgnR sb) (lift3 b)
  have hγ_xh : 0 < dot3 γ xhat := by
    dsimp [γ, sp]; rw [dot3_smul3_left]
    by_cases h : 0 < dot3 (lift3 p) xhat
    · rw [decide_eq_true h]; dsimp [sgnR]; linarith
    · rw [decide_eq_false h]; dsimp [sgnR]
      have : dot3 (lift3 p) xhat < 0 := lt_of_le_of_ne (le_of_not_gt h) hp_xhat_ne
      linarith
  have hM_vb : 0 < dot3 M vb := by
    dsimp [M, sa]; rw [dot3_smul3_left]
    by_cases h : 0 < dot3 (lift3 a) vb
    · rw [decide_eq_true h]; dsimp [sgnR]; linarith
    · rw [decide_eq_false h]; dsimp [sgnR]
      have : dot3 (lift3 a) vb < 0 := lt_of_le_of_ne (le_of_not_gt h) ha_vb_ne
      linarith
  have hN_va : 0 < dot3 N va := by
    dsimp [N, sb]; rw [dot3_smul3_left]
    by_cases h : 0 < dot3 (lift3 b) va
    · rw [decide_eq_true h]; dsimp [sgnR]; linarith
    · rw [decide_eq_false h]; dsimp [sgnR]
      have : dot3 (lift3 b) va < 0 := lt_of_le_of_ne (le_of_not_gt h) hb_va_ne
      linarith
  -- Pick a 3rd pencil point z₁ ∈ s \ {p} off line(p, a) and line(p, b), and a 2nd point z₂ on line(p, z₁)!
  obtain ⟨z₁, hz₁s, hz₁p, hz₁_not_a, hz₁_not_b⟩ :=
    exists_third_pencil_point (a := a) (b := b) hpencil
  obtain ⟨z₂, hz₂s, hz₂p, hz12_ne, hz₂_cr⟩ :=
    exists_third_on_nonordinary hps hz₁s hz₁p (hno_ord_p z₁ hz₁s hz₁p)
  let vz_raw := chartPt W z₁ p
  have hW_vz : dot3 W vz_raw = 1 := dot3_W_chartPt (hW z₁ hz₁s p hps hz₁p)
  have hp_vz : dot3 (lift3 p) vz_raw = 0 := dot3_lift3_right_chartPt W z₁ p
  have hz₁_vz : dot3 (lift3 z₁) vz_raw = 0 := dot3_lift3_left_chartPt W z₁ p
  have hz₂_vz : dot3 (lift3 z₂) vz_raw = 0 := by
    dsimp [vz_raw]; rw [chartPt_comm]; unfold chartPt; rw [dot3_smul3_right, hz₂_cr, mul_zero]
  have ha_vz_ne : dot3 (lift3 a) vz_raw ≠ 0 := by
    intro h0
    have hcr : dot3 (lift3 a) (cross3 (lift3 p) (lift3 z₁)) = 0 := by
      dsimp [vz_raw] at h0; rw [chartPt_comm] at h0; unfold chartPt at h0
      rw [dot3_smul3_right] at h0
      exact (mul_eq_zero.mp h0).resolve_left (one_div_ne_zero (hW p hps z₁ hz₁s hz₁p.symm))
    have ha_on : a ∈ line[ℝ, p, z₁] := (mem_line_iff_dot3_cross3_eq_zero hz₁p.symm).mpr hcr
    exact hz₁_not_a (affineSpan_pair_eq_of_mem_of_mem_of_ne
      (left_mem_affineSpan_pair ℝ p z₁) ha_on hpa).symm
  have hb_vz_ne : dot3 (lift3 b) vz_raw ≠ 0 := by
    intro h0
    have hcr : dot3 (lift3 b) (cross3 (lift3 p) (lift3 z₁)) = 0 := by
      dsimp [vz_raw] at h0; rw [chartPt_comm] at h0; unfold chartPt at h0
      rw [dot3_smul3_right] at h0
      exact (mul_eq_zero.mp h0).resolve_left (one_div_ne_zero (hW p hps z₁ hz₁s hz₁p.symm))
    have hb_on : b ∈ line[ℝ, p, z₁] := (mem_line_iff_dot3_cross3_eq_zero hz₁p.symm).mpr hcr
    exact hz₁_not_b (affineSpan_pair_eq_of_mem_of_mem_of_ne
      (left_mem_affineSpan_pair ℝ p z₁) hb_on hpb).symm
  -- Prove dot3 M vz_raw * dot3 N vz_raw < 0!
  -- Because in cone (M, N, γ), coneE1 ~ vb (dot3 W = 1) and coneE2 ~ va (dot3 W = 1)!
  have hdet_MN : dot3 γ (cross3 M N) ≠ 0 := by
    dsimp [γ, M, N]; rw [cross3_smul3_left, cross3_smul3_right, smul3_smul3, dot3_smul3_left, dot3_smul3_right]
    exact mul_ne_zero (sgnR_ne_zero sp) (mul_ne_zero (mul_ne_zero (sgnR_ne_zero sa) (sgnR_ne_zero sb)) hp_ab_ne)
  have hMN_opp : dot3 M vz_raw * dot3 N vz_raw < 0 := by
    -- Expand vz_raw along coneE1 M N γ (~ vb) and coneE2 M N γ (~ va), evaluate dot3 W and dot3 (lift3 z₁)!
    obtain ⟨c1, hc1, hvb_e1⟩ := eq_pos_smul_coneE1 hdet_MN hM_vb
      (by dsimp [N, vb]; rw [dot3_smul3_left, dot3_lift3_left_chartPt, mul_zero])
      (by dsimp [γ, vb]; rw [dot3_smul3_left, dot3_lift3_right_chartPt, mul_zero])
    obtain ⟨c2, hc2, hva_e2⟩ := eq_pos_smul_coneE2 hdet_MN
      (by dsimp [M, va]; rw [dot3_smul3_left, dot3_lift3_left_chartPt, mul_zero]) hN_va
      (by dsimp [γ, va]; rw [dot3_smul3_left, dot3_lift3_right_chartPt, mul_zero])
    -- Wait: if dot3 M vz_raw * dot3 N vz_raw ≥ 0, since both ≠ 0, they have the SAME sign!
    -- Orient σ = ±1 so s_vz = σ • vz_raw has dot3 M > 0 and dot3 N > 0!
    -- Wait: why can't lift3 z₁ vanish at a positive combination of va and vb?!
    -- Because z₁ ∉ {a, b} and (a, b) is ordinary so dot3 (lift3 z₁) xhat ≠ 0,
    -- AND by hside_a / hside_b, dot3 (lift3 z₁) va and dot3 (lift3 z₁) vb BOTH have ≥ 0 product with dot3 (lift3 z₁) xhat!!
    -- WAIT A SECOND!! READ THAT 3-LINE PROOF!!
    -- Since dot3 (lift3 z₁) va ≠ 0? Even if = 0, if z₁ = a impossible since ha_vz_ne!
    -- Wait: could dot3 (lift3 z₁) va = 0? If dot3 (lift3 z₁) va = 0, then z₁ ∈ line(p, a), contradicting hz₁_not_a!!
    -- SO dot3 (lift3 z₁) va ≠ 0 AND dot3 (lift3 z₁) vb ≠ 0 AND dot3 (lift3 z₁) xhat ≠ 0!!
    -- AND BY hside_a AND hside_b, BOTH dot3 (lift3 z₁) va AND dot3 (lift3 z₁) vb HAVE THE **EXACT SAME STRICT SIGN** AS dot3 (lift3 z₁) xhat!!
    -- SO NO POSITIVE COMBINATION u1 • vb + u2 • va CAN EVER HAVE dot3 (lift3 z₁) = 0!!
    have hz1_va_ne : dot3 (lift3 z₁) va ≠ 0 := by
      intro h0
      have hcr : dot3 (lift3 z₁) (cross3 (lift3 p) (lift3 a)) = 0 := by
        dsimp [va] at h0; rw [chartPt_comm] at h0; unfold chartPt at h0
        rw [dot3_smul3_right] at h0
        exact (mul_eq_zero.mp h0).resolve_left (one_div_ne_zero (hW p hps a has hpa))
      exact hz₁_not_a (affineSpan_pair_eq_of_mem_of_mem_of_ne
        (left_mem_affineSpan_pair ℝ p a) ((mem_line_iff_dot3_cross3_eq_zero hpa).mpr hcr) hz₁p.symm)
    have hz1_vb_ne : dot3 (lift3 z₁) vb ≠ 0 := by
      intro h0
      have hcr : dot3 (lift3 z₁) (cross3 (lift3 p) (lift3 b)) = 0 := by
        dsimp [vb] at h0; rw [chartPt_comm] at h0; unfold chartPt at h0
        rw [dot3_smul3_right] at h0
        exact (mul_eq_zero.mp h0).resolve_left (one_div_ne_zero (hW p hps b hbs hpb))
      exact hz₁_not_b (affineSpan_pair_eq_of_mem_of_mem_of_ne
        (left_mem_affineSpan_pair ℝ p b) ((mem_line_iff_dot3_cross3_eq_zero hpb).mpr hcr) hz₁p.symm)
    have hz1_a_ne : z₁ ≠ a := fun h => by subst h; exact hz₁_not_a rfl
    have hz1_b_ne : z₁ ≠ b := fun h => by subst h; exact hz₁_not_b rfl
    have hz1_xh_ne : dot3 (lift3 z₁) xhat ≠ 0 := by
      intro h0
      have hcr0 : dot3 (lift3 z₁) (cross3 (lift3 a) (lift3 b)) = 0 := by
        dsimp [xhat, chartPt] at h0; rw [dot3_smul3_right] at h0
        exact (mul_eq_zero.mp h0).resolve_left (one_div_ne_zero (hW a has b hbs hab))
      have hz1_ab : z₁ ∈ line[ℝ, a, b] := (mem_line_iff_dot3_cross3_eq_zero hab).mpr hcr0
      -- Contradicts hL0_ord!
      have hL' : line[ℝ, a, b] ∈ (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image fun p => line[ℝ, p.1, p.2]).filter
          fun L => (s.filter fun p => p ∈ L).card = 2 := by simpa [ordinaryLines] using hL0_ord
      have hcard2 : (s.filter fun p => p ∈ line[ℝ, a, b]).card = 2 := (Finset.mem_filter.mp hL').2
      have hsub3 : ({a, b, z₁} : Finset ℝ²) ⊆ s.filter (fun p => p ∈ line[ℝ, a, b]) := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx1 | hx2 | hx3
        · rw [hx1]; exact Finset.mem_filter.mpr ⟨has, left_mem_affineSpan_pair ℝ a b⟩
        · rw [hx2]; exact Finset.mem_filter.mpr ⟨hbs, right_mem_affineSpan_pair ℝ a b⟩
        · rw [hx3]; exact Finset.mem_filter.mpr ⟨hz₁s, hz1_ab⟩
      have hcard3 : ({a, b, z₁} : Finset ℝ²).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hz1_a_ne.symm]),
            Finset.card_pair hz1_b_ne.symm]
      have hle := Finset.card_le_card hsub3
      omega
    have hsa_z1 : 0 < dot3 (lift3 z₁) va * dot3 (lift3 z₁) xhat :=
      lt_of_le_of_ne (hside_a z₁ hz₁s hz1_a_ne) (mul_ne_zero hz1_va_ne hz1_xh_ne).symm
    have hsb_z1 : 0 < dot3 (lift3 z₁) vb * dot3 (lift3 z₁) xhat :=
      lt_of_le_of_ne (hside_b z₁ hz₁s hz1_b_ne) (mul_ne_zero hz1_vb_ne hz1_xh_ne).symm
    have hvavb_same : 0 < dot3 (lift3 z₁) va * dot3 (lift3 z₁) vb := by
      have hsq : 0 < (dot3 (lift3 z₁) xhat) ^ 2 := sq_pos_of_ne_zero hz1_xh_ne
      nlinarith
    have hvz_dec := dot3_decomp_cone hdet_MN (lift3 z₁) vz_raw
    have hγ_vz : dot3 γ vz_raw = 0 := by dsimp [γ]; rw [dot3_smul3_left, hp_vz, mul_zero]
    rw [hz₁_vz, hγ_vz, zero_div, zero_mul, add_zero] at hvz_dec
    have he1_z1 : dot3 (lift3 z₁) (coneE1 M N γ) = (1 / c1) * dot3 (lift3 z₁) vb := by
      rw [hvb_e1, dot3_smul3_right, ← mul_assoc, one_div_mul_cancel (ne_of_gt hc1), one_mul]
    have he2_z1 : dot3 (lift3 z₁) (coneE2 M N γ) = (1 / c2) * dot3 (lift3 z₁) va := by
      rw [hva_e2, dot3_smul3_right, ← mul_assoc, one_div_mul_cancel (ne_of_gt hc2), one_mul]
    rw [he1_z1, he2_z1] at hvz_dec
    have hd1 : 0 < dot3 M (coneE1 M N γ) := (coneE1_props hdet_MN).1
    have hd2 : 0 < dot3 N (coneE2 M N γ) := (coneE2_props hdet_MN).2.1
    have hM_vz_ne : dot3 M vz_raw ≠ 0 := by
      dsimp [M]; rw [dot3_smul3_left]; exact mul_ne_zero (sgnR_ne_zero sa) ha_vz_ne
    have hN_vz_ne : dot3 N vz_raw ≠ 0 := by
      dsimp [N]; rw [dot3_smul3_left]; exact mul_ne_zero (sgnR_ne_zero sb) hb_vz_ne
    by_contra hge
    have hgt : 0 < dot3 M vz_raw * dot3 N vz_raw :=
      lt_of_le_of_ne (le_of_not_gt hge) (mul_ne_zero hM_vz_ne hN_vz_ne).symm
    -- Multiply hvz_dec by dot3 M vz_raw * dot3 (lift3 z₁) vb: both terms become strictly positive!
    have hpos_k1 : 0 < 1 / c1 / dot3 M (coneE1 M N γ) := div_pos (one_div_pos.mpr hc1) hd1
    have hpos_k2 : 0 < 1 / c2 / dot3 N (coneE2 M N γ) := div_pos (one_div_pos.mpr hc2) hd2
    have hcomb : 0 = (1 / c1 / dot3 M (coneE1 M N γ)) * ((dot3 M vz_raw) ^ 2 * (dot3 (lift3 z₁) vb) ^ 2) +
        (1 / c2 / dot3 N (coneE2 M N γ)) * ((dot3 M vz_raw * dot3 N vz_raw) *
          (dot3 (lift3 z₁) va * dot3 (lift3 z₁) vb)) := by
      linear_combination (dot3 M vz_raw * dot3 (lift3 z₁) vb) * hvz_dec
    have hsqM : 0 < (dot3 M vz_raw) ^ 2 := sq_pos_of_ne_zero hM_vz_ne
    have hsqvb : 0 < (dot3 (lift3 z₁) vb) ^ 2 := sq_pos_of_ne_zero hz1_vb_ne
    have ht1_pos : 0 < (1 / c1 / dot3 M (coneE1 M N γ)) * ((dot3 M vz_raw) ^ 2 * (dot3 (lift3 z₁) vb) ^ 2) :=
      mul_pos hpos_k1 (mul_pos hsqM hsqvb)
    have ht2_pos : 0 < (1 / c2 / dot3 N (coneE2 M N γ)) * ((dot3 M vz_raw * dot3 N vz_raw) *
        (dot3 (lift3 z₁) va * dot3 (lift3 z₁) vb)) :=
      mul_pos hpos_k2 (mul_pos hgt hvavb_same)
    linarith
  -- Orient vz₁ for T₁ = (!sa, sb, sp) and vz₂ = smul3 (-1) vz₁ for T₂ = (sa, !sb, sp)!
  let vz₁ : Vec3 := if 0 < dot3 N vz_raw then vz_raw else smul3 (-1) vz_raw
  have hN_vz1 : 0 < dot3 N vz₁ := by
    dsimp [vz₁]
    by_cases h : 0 < dot3 N vz_raw
    · simp [h]
    · have hN_ne : dot3 N vz_raw ≠ 0 := fun h0 => by rw [h0, mul_zero] at hMN_opp; exact lt_irrefl 0 hMN_opp
      have hlt : dot3 N vz_raw < 0 := lt_of_le_of_ne (le_of_not_gt h) hN_ne
      simp only [h, ↓reduceIte, dot3_smul3_right]; linarith
  have hM_vz1 : dot3 M vz₁ < 0 := by
    dsimp [vz₁]
    by_cases h : 0 < dot3 N vz_raw
    · simp only [h, ↓reduceIte]; nlinarith
    · simp only [h, ↓reduceIte, dot3_smul3_right]
      have hN_ne : dot3 N vz_raw ≠ 0 := fun h0 => by rw [h0, mul_zero] at hMN_opp; exact lt_irrefl 0 hMN_opp
      have hlt : dot3 N vz_raw < 0 := lt_of_le_of_ne (le_of_not_gt h) hN_ne
      have : 0 < dot3 M vz_raw := by nlinarith
      linarith
  have hsgn_not : ∀ b0 : Bool, smul3 (sgnR (!b0)) = fun v => smul3 (-1) (smul3 (sgnR b0) v) := by
    intro b0; funext v; cases b0 <;> (ext <;> dsimp [sgnR, smul3] <;> ring)
  let α₁ := smul3 (sgnR (!sa)) (lift3 a)
  let β₁ := smul3 (sgnR sb) (lift3 b)
  have hα₁_eq : α₁ = smul3 (-1) M := by
    dsimp [α₁, M]; cases sa <;> (ext <;> dsimp [sgnR, smul3] <;> ring)
  have hdet_T1 : dot3 γ (cross3 α₁ β₁) ≠ 0 := by
    dsimp [γ, α₁, β₁]; rw [cross3_smul3_left, cross3_smul3_right, smul3_smul3, dot3_smul3_left, dot3_smul3_right]
    exact mul_ne_zero (sgnR_ne_zero sp) (mul_ne_zero (mul_ne_zero (sgnR_ne_zero (!sa)) (sgnR_ne_zero sb)) hp_ab_ne)
  have hα₁_vz1 : 0 < dot3 α₁ vz₁ := by rw [hα₁_eq, dot3_smul3_left]; linarith
  have hγ_vz1 : dot3 γ vz₁ = 0 := by
    dsimp [vz₁, γ]; split_ifs <;> simp [dot3_smul3_left, dot3_smul3_right, hp_vz]
  have hz1_vz1 : dot3 (lift3 z₁) vz₁ = 0 := by
    dsimp [vz₁]; split_ifs <;> simp [dot3_smul3_right, hz₁_vz]
  have hz2_vz1 : dot3 (lift3 z₂) vz₁ = 0 := by
    dsimp [vz₁]; split_ifs <;> simp [dot3_smul3_right, hz₂_vz]
  have hne_T1 : (conePairs s α₁ β₁ γ).Nonempty :=
    conePairs_nonempty_of_open_base has hbs hdet_T1 hz₁s hz₂s hz₁p hz₂p hz12_ne.symm
      hα₁_vz1 hN_vz1 hγ_vz1 hz1_vz1 hz2_vz1
  -- Prove hbase_meet for T₁ via base_opp_of_side23_nonneg (since e2 ~ va and e3 ~ xhat)!
  obtain ⟨c2_T1, hc2_T1, hva_e2_T1⟩ := eq_pos_smul_coneE2 hdet_T1
    (by rw [hα₁_eq, dot3_smul3_left]; dsimp [M, va]; rw [dot3_smul3_left, dot3_lift3_left_chartPt]; ring)
    hN_va (by dsimp [γ, va]; rw [dot3_smul3_left, dot3_lift3_right_chartPt, mul_zero])
  obtain ⟨c3_T1, hc3_T1, hxh_e3_T1⟩ := eq_pos_smul_coneE3 hdet_T1
    (by rw [hα₁_eq, dot3_smul3_left]; dsimp [M, xhat]; rw [dot3_smul3_left, dot3_lift3_left_chartPt]; ring)
    (by dsimp [β₁, xhat]; rw [dot3_smul3_left, dot3_lift3_right_chartPt, mul_zero]) hγ_xh
  have hbase_T1 : ∀ c ∈ s, c ≠ p → ∀ x : Vec3, InConeSharp α₁ β₁ γ x → dot3 (lift3 c) x = 0 →
      dot3 (lift3 c) (coneE1 α₁ β₁ γ) * dot3 (lift3 c) (coneE2 α₁ β₁ γ) ≤ 0 := by
    intro c hcs _hcp x hx hcx
    refine base_opp_of_side23_nonneg hdet_T1 hx hcx ?_
    by_cases hca : c = a
    · subst hca
      have ha_e2 : dot3 (lift3 c) (coneE2 α₁ β₁ γ) = 0 := by
        have := (coneE2_props hdet_T1).1; dsimp [α₁] at this; rw [dot3_smul3_left] at this
        exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero (!sa))
      rw [ha_e2, zero_mul]
    · have hsa_c : 0 ≤ dot3 (lift3 c) va * dot3 (lift3 c) xhat := hside_a c hcs hca
      rw [hva_e2_T1, hxh_e3_T1, dot3_smul3_right, dot3_smul3_right] at hsa_c
      have hpos : 0 < c2_T1 * c3_T1 := mul_pos hc2_T1 hc3_T1
      have hring : (c2_T1 * dot3 (lift3 c) (coneE2 α₁ β₁ γ)) * (c3_T1 * dot3 (lift3 c) (coneE3 α₁ β₁ γ)) =
          (c2_T1 * c3_T1) * (dot3 (lift3 c) (coneE2 α₁ β₁ γ) * dot3 (lift3 c) (coneE3 α₁ β₁ γ)) := by ring
      rw [hring] at hsa_c
      exact nonneg_of_mul_nonneg_right hsa_c hpos
  obtain ⟨u₁, hu₁s, w₁, hw₁s, huw₁, hx1_in, hL1_ord, hL1_att⟩ :=
    lemma_5_6_cone hps hdet_T1 hne_T1 hbase_T1 (fun m hms hmp _ _ _ _ _ => hno_ord_p m hms hmp)
  -- Now T₂ = (sa, !sb, sp):
  let α₂ := smul3 (sgnR sa) (lift3 a)
  let β₂ := smul3 (sgnR (!sb)) (lift3 b)
  let vz₂ := smul3 (-1) vz₁
  have hβ₂_eq : β₂ = smul3 (-1) N := by
    dsimp [β₂, N]; cases sb <;> (ext <;> dsimp [sgnR, smul3] <;> ring)
  have hdet_T2 : dot3 γ (cross3 α₂ β₂) ≠ 0 := by
    dsimp [γ, α₂, β₂]; rw [cross3_smul3_left, cross3_smul3_right, smul3_smul3, dot3_smul3_left, dot3_smul3_right]
    exact mul_ne_zero (sgnR_ne_zero sp) (mul_ne_zero (mul_ne_zero (sgnR_ne_zero sa) (sgnR_ne_zero (!sb))) hp_ab_ne)
  have hα₂_vz2 : 0 < dot3 α₂ vz₂ := by dsimp [α₂, vz₂]; change 0 < dot3 M (smul3 (-1) vz₁); rw [dot3_smul3_right]; linarith
  have hβ₂_vz2 : 0 < dot3 β₂ vz₂ := by rw [hβ₂_eq, dot3_smul3_left]; dsimp [vz₂]; rw [dot3_smul3_right]; linarith
  have hγ_vz2 : dot3 γ vz₂ = 0 := by dsimp [vz₂]; rw [dot3_smul3_right, hγ_vz1, mul_zero]
  have hz1_vz2 : dot3 (lift3 z₁) vz₂ = 0 := by dsimp [vz₂]; rw [dot3_smul3_right, hz1_vz1, mul_zero]
  have hz2_vz2 : dot3 (lift3 z₂) vz₂ = 0 := by dsimp [vz₂]; rw [dot3_smul3_right, hz2_vz1, mul_zero]
  have hne_T2 : (conePairs s α₂ β₂ γ).Nonempty :=
    conePairs_nonempty_of_open_base has hbs hdet_T2 hz₁s hz₂s hz₁p hz₂p hz12_ne.symm
      hα₂_vz2 hβ₂_vz2 hγ_vz2 hz1_vz2 hz2_vz2
  obtain ⟨c1_T2, hc1_T2, hvb_e1_T2⟩ := eq_pos_smul_coneE1 hdet_T2 hM_vb
    (by rw [hβ₂_eq, dot3_smul3_left]; dsimp [N, vb]; rw [dot3_smul3_left, dot3_lift3_left_chartPt]; ring)
    (by dsimp [γ, vb]; rw [dot3_smul3_left, dot3_lift3_right_chartPt, mul_zero])
  obtain ⟨c3_T2, hc3_T2, hxh_e3_T2⟩ := eq_pos_smul_coneE3 hdet_T2
    (by dsimp [α₂, xhat]; rw [dot3_smul3_left, dot3_lift3_left_chartPt, mul_zero])
    (by rw [hβ₂_eq, dot3_smul3_left]; dsimp [N, xhat]; rw [dot3_smul3_left, dot3_lift3_right_chartPt]; ring) hγ_xh
  have hbase_T2 : ∀ c ∈ s, c ≠ p → ∀ x : Vec3, InConeSharp α₂ β₂ γ x → dot3 (lift3 c) x = 0 →
      dot3 (lift3 c) (coneE1 α₂ β₂ γ) * dot3 (lift3 c) (coneE2 α₂ β₂ γ) ≤ 0 := by
    intro c hcs _hcp x hx hcx
    refine base_opp_of_side13_nonneg hdet_T2 hx hcx ?_
    by_cases hcb : c = b
    · subst hcb
      have hb_e1 : dot3 (lift3 c) (coneE1 α₂ β₂ γ) = 0 := by
        have := (coneE1_props hdet_T2).2.1; dsimp [β₂] at this; rw [dot3_smul3_left] at this
        exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero (!sb))
      rw [hb_e1, zero_mul]
    · have hsb_c : 0 ≤ dot3 (lift3 c) vb * dot3 (lift3 c) xhat := hside_b c hcs hcb
      rw [hvb_e1_T2, hxh_e3_T2, dot3_smul3_right, dot3_smul3_right] at hsb_c
      have hpos : 0 < c1_T2 * c3_T2 := mul_pos hc1_T2 hc3_T2
      have hring : (c1_T2 * dot3 (lift3 c) (coneE1 α₂ β₂ γ)) * (c3_T2 * dot3 (lift3 c) (coneE3 α₂ β₂ γ)) =
          (c1_T2 * c3_T2) * (dot3 (lift3 c) (coneE1 α₂ β₂ γ) * dot3 (lift3 c) (coneE3 α₂ β₂ γ)) := by ring
      rw [hring] at hsb_c
      exact nonneg_of_mul_nonneg_right hsb_c hpos
  obtain ⟨u₂, hu₂s, w₂, hw₂s, huw₂, hx2_in, hL2_ord, hL2_att⟩ :=
    lemma_5_6_cone hps hdet_T2 hne_T2 hbase_T2 (fun m hms hmp _ _ _ _ _ => hno_ord_p m hms hmp)
  -- Prove {line[ℝ, a, b], line[ℝ, u₁, w₁], line[ℝ, u₂, w₂]} are 3 distinct elements of filter!
  let L0 := line[ℝ, a, b]
  let L1 := line[ℝ, u₁, w₁]
  let L2 := line[ℝ, u₂, w₂]
  have hγ_ab_ne : dot3 γ (cross3 (lift3 a) (lift3 b)) ≠ 0 := by
    dsimp [γ]; rw [dot3_smul3_left]; exact mul_ne_zero (sgnR_ne_zero sp) hp_ab_ne
  have h01_ne : L0 ≠ L1 := by
    intro heq
    have hv := orientPos_eq_of_ordinary_line_eq has hbs hab hu₁s hw₁s huw₁ hL0_ord hγ_ab_ne heq
    let v0 := orientPos (cross3 (lift3 a) (lift3 b)) γ
    obtain ⟨σ0, _, hv0⟩ := orientPos_eq_smul3 (cross3 (lift3 a) (lift3 b)) γ
    have hM0 : dot3 α₁ v0 = 0 := by
      dsimp [v0, α₁]; rw [hv0, dot3_smul3_left, dot3_smul3_right, dot3_cross3_self_left]; ring
    have hN0 : dot3 β₁ v0 = 0 := by
      dsimp [v0, β₁]; rw [hv0, dot3_smul3_left, dot3_smul3_right, dot3_cross3_self_right]; ring
    have hab1 := hx1_in.2.2.1
    change 0 < dot3 α₁ (orientPos (cross3 (lift3 u₁) (lift3 w₁)) γ) +
      dot3 β₁ (orientPos (cross3 (lift3 u₁) (lift3 w₁)) γ) at hab1
    rw [← hv] at hab1
    change 0 < dot3 α₁ v0 + dot3 β₁ v0 at hab1
    linarith
  have h02_ne : L0 ≠ L2 := by
    intro heq
    have hv := orientPos_eq_of_ordinary_line_eq has hbs hab hu₂s hw₂s huw₂ hL0_ord hγ_ab_ne heq
    let v0 := orientPos (cross3 (lift3 a) (lift3 b)) γ
    obtain ⟨σ0, _, hv0⟩ := orientPos_eq_smul3 (cross3 (lift3 a) (lift3 b)) γ
    have hM0 : dot3 α₂ v0 = 0 := by
      dsimp [v0, α₂]; rw [hv0, dot3_smul3_left, dot3_smul3_right, dot3_cross3_self_left]; ring
    have hN0 : dot3 β₂ v0 = 0 := by
      dsimp [v0, β₂]; rw [hv0, dot3_smul3_left, dot3_smul3_right, dot3_cross3_self_right]; ring
    have hab2 := hx2_in.2.2.1
    change 0 < dot3 α₂ (orientPos (cross3 (lift3 u₂) (lift3 w₂)) γ) +
      dot3 β₂ (orientPos (cross3 (lift3 u₂) (lift3 w₂)) γ) at hab2
    rw [← hv] at hab2
    change 0 < dot3 α₂ v0 + dot3 β₂ v0 at hab2
    linarith
  have h12_ne : L1 ≠ L2 := by
    intro heq
    have hγ1_ne : dot3 γ (cross3 (lift3 u₁) (lift3 w₁)) ≠ 0 := by
      intro h0
      have hpos := hx1_in.2.2.2
      obtain ⟨σ, _, hor⟩ := orientPos_eq_smul3 (cross3 (lift3 u₁) (lift3 w₁)) γ
      change 0 < dot3 γ (orientPos (cross3 (lift3 u₁) (lift3 w₁)) γ) at hpos
      rw [hor, dot3_smul3_right, h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    have hv := orientPos_eq_of_ordinary_line_eq hu₁s hw₁s huw₁ hu₂s hw₂s huw₂ hL1_ord hγ1_ne heq
    let v1 := orientPos (cross3 (lift3 u₁) (lift3 w₁)) γ
    let v2 := orientPos (cross3 (lift3 u₂) (lift3 w₂)) γ
    have h1_α : 0 ≤ dot3 α₁ v1 := hx1_in.1
    have h1_β : 0 ≤ dot3 β₁ v1 := hx1_in.2.1
    have h1_sum : 0 < dot3 α₁ v1 + dot3 β₁ v1 := hx1_in.2.2.1
    have h2_α : 0 ≤ dot3 α₂ v1 := by have := hx2_in.1; dsimp only [γ] at hv ⊢; change 0 ≤ dot3 α₂ (orientPos (cross3 (lift3 u₂) (lift3 w₂)) (smul3 (sgnR sp) (lift3 p))) at this; rwa [← hv] at this
    have h2_β : 0 ≤ dot3 β₂ v1 := by have := hx2_in.2.1; dsimp only [γ] at hv ⊢; change 0 ≤ dot3 β₂ (orientPos (cross3 (lift3 u₂) (lift3 w₂)) (smul3 (sgnR sp) (lift3 p))) at this; rwa [← hv] at this
    have hanti_α : dot3 α₁ v1 = -dot3 α₂ v1 := by rw [hα₁_eq, dot3_smul3_left]; dsimp [α₂, M]; ring
    have hanti_β : dot3 β₂ v1 = -dot3 β₁ v1 := by rw [hβ₂_eq, dot3_smul3_left]; dsimp [β₁, N]; ring
    linarith
  have hsub : ({L0, L1, L2} : Finset (AffineSubspace ℝ ℝ²)) ⊆
      (ordinaryLines s).filter (fun L => IsLineAttached s p L) := by
    intro L hL; simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with hL0 | hL1 | hL2
    · rw [hL0]; exact Finset.mem_filter.mpr ⟨hL0_ord, hL0_att⟩
    · rw [hL1]; exact Finset.mem_filter.mpr ⟨hL1_ord, hL1_att⟩
    · rw [hL2]; exact Finset.mem_filter.mpr ⟨hL2_ord, hL2_att⟩
  have hcard3 : ({L0, L1, L2} : Finset (AffineSubspace ℝ ℝ²)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01_ne, h02_ne]), Finset.card_pair h12_ne]
  have hle := Finset.card_le_card hsub
  omega

end Erdos210
