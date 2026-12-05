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

@[expose] public section

namespace Erdos210

open EuclideanGeometry
open scoped BigOperators

/-- **Felsner Lemma 5.6 in Pure 3D Simplicial Cone Form (`lemma_5_6_cone`):**
Let `α, β, γ` (`γ = sp • lift3 p`) satisfy `dot3 γ (cross3 α β) ≠ 0`. Suppose:
1. `(conePairs s α β γ).Nonempty`,
2. Every `c ∈ s \ {p}` whose lift vanishes at a `InConeSharp α β γ` vertex meets `[e₁, e₂]`
   (`dot3 (lift3 c) e₁ * dot3 (lift3 c) e₂ ≤ 0`),
3. No point in the **open** base `{ dot3 α > 0, dot3 β > 0, dot3 γ = 0 }` comes from an ordinary
   line through `p` (`line[ℝ, p, m] ∉ ordinaryLines s`).
Then a `baryHeight`-minimizing pair `(u, w) ∈ conePairs s α β γ` spans an ordinary line
`line[ℝ, u, w] ∈ ordinaryLines s` attached to `p` (`IsLineAttached s p line[ℝ, u, w]`)! -/
theorem lemma_5_6_cone {s : Finset ℝ²} {p : ℝ²} {α β : Vec3} {sp : Bool}
    (hps : p ∈ s)
    (hdet : dot3 (smul3 (sgnR sp) (lift3 p)) (cross3 α β) ≠ 0)
    (hne : (conePairs s α β (smul3 (sgnR sp) (lift3 p))).Nonempty)
    (hbase_meet : ∀ c ∈ s, c ≠ p → ∀ x : Vec3, InConeSharp α β (smul3 (sgnR sp) (lift3 p)) x →
      dot3 (lift3 c) x = 0 →
      dot3 (lift3 c) (coneE1 α β (smul3 (sgnR sp) (lift3 p))) *
        dot3 (lift3 c) (coneE2 α β (smul3 (sgnR sp) (lift3 p))) ≤ 0)
    (hopen_nonord : ∀ m ∈ s, m ≠ p → ∀ vm : Vec3,
      0 < dot3 α vm → 0 < dot3 β vm → dot3 (smul3 (sgnR sp) (lift3 p)) vm = 0 →
      dot3 (lift3 m) vm = 0 → line[ℝ, p, m] ∉ ordinaryLines s) :
    ∃ u ∈ s, ∃ w ∈ s, u ≠ w ∧
      InConeSharp α β (smul3 (sgnR sp) (lift3 p))
        (orientPos (cross3 (lift3 u) (lift3 w)) (smul3 (sgnR sp) (lift3 p))) ∧
      line[ℝ, u, w] ∈ ordinaryLines s ∧
      IsLineAttached s p line[ℝ, u, w] := by
  classical
  let γ := smul3 (sgnR sp) (lift3 p)
  let g : ℝ² × ℝ² → ℝ := fun q => baryHeight α β γ (orientPos (cross3 (lift3 q.1) (lift3 q.2)) γ)
  obtain ⟨⟨u, w⟩, huw_mem, hmin⟩ := Finset.exists_min_image (conePairs s α β γ) g hne
  have huw_mem' : (u, w) ∈ (s ×ˢ s).filter fun q =>
      q.1 ≠ q.2 ∧ dot3 γ (cross3 (lift3 q.1) (lift3 q.2)) ≠ 0 ∧
      InConeSharp α β γ (orientPos (cross3 (lift3 q.1) (lift3 q.2)) γ) := by
    simpa [conePairs, γ] using huw_mem
  rcases Finset.mem_filter.mp huw_mem' with ⟨huw_prod, huw, hγ_uw_ne, hxstar_in⟩
  rcases Finset.mem_product.mp huw_prod with ⟨hus, hws⟩
  dsimp at huw hγ_uw_ne hxstar_in
  let v_uw := cross3 (lift3 u) (lift3 w)
  let xstar := orientPos v_uw γ
  obtain ⟨sx, hsx_pm, hxstar_eq⟩ := orientPos_eq_smul3 v_uw γ
  have hsx_ne : sx ≠ 0 := by rcases hsx_pm with rfl | rfl <;> norm_num
  have hpu : p ≠ u := by
    intro h; subst h
    exact hγ_uw_ne (by dsimp [γ, v_uw]; rw [dot3_smul3_left, dot3_cross3_self_left, mul_zero])
  have hpw : p ≠ w := by
    intro h; subst h
    exact hγ_uw_ne (by dsimp [γ, v_uw]; rw [dot3_smul3_left, dot3_cross3_self_right, mul_zero])
  have huxstar : dot3 (lift3 u) xstar = 0 := by
    dsimp only [xstar]; rw [hxstar_eq, dot3_smul3_right]; exact mul_eq_zero_of_right sx (dot3_cross3_self_left _ _)
  have hwxstar : dot3 (lift3 w) xstar = 0 := by
    dsimp only [xstar]; rw [hxstar_eq, dot3_smul3_right]; exact mul_eq_zero_of_right sx (dot3_cross3_self_right _ _)
  -- Helper: any x' = linComb3 a vk b xstar (a, b > 0) with vk ∈ [e1, e2] and dot3 (lift3 z) x' = 0
  -- and dot3 (lift3 d) x' = 0 (z, d ∈ s, z ≠ d) contradicts minimality of (u, w)!
  have hno_lower : ∀ (z d : ℝ²) (vk : Vec3) (a b : ℝ),
      z ∈ s → d ∈ s → z ≠ d →
      0 ≤ dot3 α vk → 0 ≤ dot3 β vk → dot3 γ vk = 0 → 0 < dot3 α vk + dot3 β vk →
      0 < a → 0 < b →
      dot3 (lift3 z) (linComb3 a vk b xstar) = 0 →
      dot3 (lift3 d) (linComb3 a vk b xstar) = 0 → False := by
    intro z d vk a b hzs hds hzd hαk hβk hγk habk ha hb hz0 hd0
    let x' := linComb3 a vk b xstar
    rcases hxstar_in with ⟨hαx, hβx, _habx, hγx⟩
    have hα' : dot3 α x' = a * dot3 α vk + b * dot3 α xstar := dot3_linComb3_right _ _ _ _ _
    have hβ' : dot3 β x' = a * dot3 β vk + b * dot3 β xstar := dot3_linComb3_right _ _ _ _ _
    have hγ' : dot3 γ x' = b * dot3 γ xstar := by
      rw [dot3_linComb3_right, hγk]; ring
    have hγ'_pos : 0 < dot3 γ x' := by rw [hγ']; positivity
    have hx'_ne : x' ≠ ⟨0, 0, 0⟩ := fun h0 => by rw [h0] at hγ'_pos; simp [dot3] at hγ'_pos
    obtain ⟨c, hc_ne, hx'_eq⟩ := eq_smul3_cross3_of_ortho hzd hx'_ne hz0 hd0
    have hγ_zd_ne : dot3 γ (cross3 (lift3 z) (lift3 d)) ≠ 0 := by
      intro h0; rw [hx'_eq, dot3_smul3_right, h0, mul_zero] at hγ'_pos; exact lt_irrefl 0 hγ'_pos
    have hor_zd : orientPos (cross3 (lift3 z) (lift3 d)) γ = smul3 (1 / |c|) x' := by
      have hcp_prod : 0 < c * dot3 (cross3 (lift3 z) (lift3 d)) γ := by
        rw [dot3_comm]; rwa [hx'_eq, dot3_smul3_right] at hγ'_pos
      unfold orientPos
      rw [hx'_eq, smul3_smul3]
      by_cases hcp : 0 < c
      · have hvp : 0 < dot3 (cross3 (lift3 z) (lift3 d)) γ := by nlinarith
        simp only [hvp, ↓reduceIte, abs_of_pos hcp, one_div_mul_cancel hc_ne]; ext <;> simp [smul3]
      · have hcn : c < 0 := lt_of_le_of_ne (le_of_not_gt hcp) hc_ne
        have hvn : ¬ (0 < dot3 (cross3 (lift3 z) (lift3 d)) γ) := by nlinarith
        simp only [hvn, ↓reduceIte, abs_of_neg hcn]; ext <;> dsimp [smul3] <;> field_simp [hc_ne] <;> ring
    have hpos_inv : 0 < 1 / |c| := one_div_pos.mpr (abs_pos.mpr hc_ne)
    have hzd_in : (z, d) ∈ conePairs s α β γ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hzs, hds⟩, hzd, hγ_zd_ne, ?_⟩
      rw [hor_zd]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [dot3_smul3_right, hα']; positivity
      · rw [dot3_smul3_right, hβ']; positivity
      · rw [dot3_smul3_right, dot3_smul3_right, hα', hβ']
        have : 0 < a * (dot3 α vk + dot3 β vk) := mul_pos ha habk
        have : 0 ≤ b * (dot3 α xstar + dot3 β xstar) := mul_nonneg (le_of_lt hb) (by linarith)
        nlinarith
      · rw [dot3_smul3_right]; exact mul_pos hpos_inv hγ'_pos
    have hbh_eq : baryHeight α β γ (orientPos (cross3 (lift3 z) (lift3 d)) γ) =
        baryHeight α β γ x' := by
      rw [hor_zd]; unfold baryHeight
      rw [dot3_smul3_right, dot3_smul3_right, dot3_smul3_right]
      have hinv_ne : (1 / |c| : ℝ) ≠ 0 := ne_of_gt hpos_inv
      have hden_eq : 1 / |c| * dot3 α x' + 1 / |c| * dot3 β x' + 1 / |c| * dot3 γ x' =
          1 / |c| * (dot3 α x' + dot3 β x' + dot3 γ x') := by ring
      rw [hden_eq, mul_div_mul_left _ _ hinv_ne]
    have hbh_lt : baryHeight α β γ x' < baryHeight α β γ xstar := by
      unfold baryHeight
      have hden_x : 0 < dot3 α xstar + dot3 β xstar + dot3 γ xstar := by linarith
      have hden_x' : 0 < dot3 α x' + dot3 β x' + dot3 γ x' := by rw [hα', hβ', hγ']; nlinarith
      rw [div_lt_div_iff₀ hden_x' hden_x, hγ', hα', hβ']
      have : 0 < dot3 γ xstar * (a * (dot3 α vk + dot3 β vk)) := mul_pos hγx (mul_pos ha habk)
      linarith
    have hle := hmin (z, d) hzd_in
    dsimp [g] at hle
    rw [hbh_eq] at hle
    exact not_lt_of_ge hle hbh_lt
  -- Base intersections wu, ww of lift3 u, lift3 w with [e1, e2]:
  obtain ⟨wu, hwu0, hαwu, hβwu, hγwu, habwu⟩ :=
    exists_base_inter_of_opp hdet (hbase_meet u hus hpu.symm xstar hxstar_in huxstar)
  obtain ⟨ww, hww0, hαww, hβww, hγww, habww⟩ :=
    exists_base_inter_of_opp hdet (hbase_meet w hws hpw.symm xstar hxstar_in hwxstar)
  -- Step 1: Prove (u, w) is ordinary!
  have hord : ∀ t ∈ s, t ≠ u → t ≠ w → dot3 (lift3 t) v_uw ≠ 0 := by
    intro k hks hku hkw hk0
    have hkxstar : dot3 (lift3 k) xstar = 0 := by
      dsimp only [xstar]; rw [hxstar_eq, dot3_smul3_right, hk0, mul_zero]
    exfalso
    have hkp' : k ≠ p := by
      intro h; subst h
      exact hγ_uw_ne (by dsimp [γ]; rw [dot3_smul3_left, hk0, mul_zero])
    obtain ⟨wk, hwk0, hαwk, hβwk, hγwk, habwk⟩ :=
      exists_base_inter_of_opp hdet (hbase_meet k hks hkp' xstar hxstar_in hkxstar)
    let pts : Fin 3 → ℝ² := ![u, w, k]
    let vecs : Fin 3 → Vec3 := ![wu, ww, wk]
    have hpts_s : ∀ i, pts i ∈ s := by intro i; fin_cases i <;> assumption
    have hpts_ne_p : ∀ i, pts i ≠ p := by
      intro i; fin_cases i
      · exact hpu.symm
      · exact hpw.symm
      · exact hkp'
    have hpts_inj : Function.Injective pts := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> dsimp [pts] at hij <;> try rfl
      · exact (huw hij).elim
      · exact (hku hij.symm).elim
      · exact (huw hij.symm).elim
      · exact (hkw hij.symm).elim
      · exact (hku hij).elim
      · exact (hkw hij).elim
    have hvecs_ortho_pt : ∀ i, dot3 (lift3 (pts i)) (vecs i) = 0 := by
      intro i; fin_cases i <;> assumption
    have hpts_xstar : ∀ i, dot3 (lift3 (pts i)) xstar = 0 := by
      intro i; fin_cases i <;> assumption
    have hvecs_γ : ∀ i, dot3 γ (vecs i) = 0 := by intro i; fin_cases i <;> assumption
    have hvecs_α : ∀ i, 0 ≤ dot3 α (vecs i) := by intro i; fin_cases i <;> assumption
    have hvecs_β : ∀ i, 0 ≤ dot3 β (vecs i) := by intro i; fin_cases i <;> assumption
    have hvecs_ab : ∀ i, 0 < dot3 α (vecs i) + dot3 β (vecs i) := by intro i; fin_cases i <;> assumption
    have hvecs_pair : ∀ i j, i ≠ j → cross3 (vecs i) (vecs j) ≠ ⟨0, 0, 0⟩ := by
      intro i j hij hcr
      have hj_ne : vecs j ≠ ⟨0, 0, 0⟩ := fun h0 => by
        have := hvecs_ab j; rw [h0] at this; simp [dot3] at this
      have heq := eq_smul3_of_cross3_eq_zero hcr hj_ne
      have hc_ne : dot3 (vecs i) (vecs j) / dot3 (vecs j) (vecs j) ≠ 0 := by
        intro hc0; rw [hc0] at heq
        have hi0 : vecs i = ⟨0, 0, 0⟩ := by rw [heq]; ext <;> simp [smul3]
        have := hvecs_ab i; rw [hi0] at this; simp [dot3] at this
      -- Then lift3 (pts j) vanishes at vecs i AND xstar!
      have hj_vi : dot3 (lift3 (pts j)) (vecs i) = 0 := by
        rw [heq, dot3_smul3_right, hvecs_ortho_pt j, mul_zero]
      have hvixstar : cross3 (vecs i) xstar ≠ ⟨0, 0, 0⟩ := by
        intro hcr_x
        have hγ_xstar_pos : 0 < dot3 γ xstar := hxstar_in.2.2.2
        have hx_ne : xstar ≠ ⟨0, 0, 0⟩ := fun h0 => by
          rw [h0] at hγ_xstar_pos; simp [dot3] at hγ_xstar_pos
        have heq_x := eq_smul3_of_cross3_eq_zero hcr_x hx_ne
        have hγ0 : dot3 γ (vecs i) = (dot3 (vecs i) xstar / dot3 xstar xstar) * dot3 γ xstar := by
          conv_lhs => rw [heq_x]
          rw [dot3_smul3_right]
        rw [hvecs_γ i] at hγ0
        rcases mul_eq_zero.mp hγ0.symm with hdiv0 | hγx0
        · rw [hdiv0] at heq_x
          have hi0 : vecs i = ⟨0, 0, 0⟩ := by rw [heq_x]; ext <;> simp [smul3]
          have := hvecs_ab i; rw [hi0] at this; simp [dot3] at this
        · linarith
      exact hij (hpts_inj (eq_of_lift3_ortho_pair hvixstar
        (hvecs_ortho_pt i) (hpts_xstar i) hj_vi (hpts_xstar j)))
    obtain ⟨i₁, i₂, i₃, hi21, hi23, hi13, hα_mid, hβ_mid, c₁, c₃, t, hc₁, hc₃, ht0, ht1, hmid_eq⟩ :=
      three_base_points_middle hdet vecs hvecs_α hvecs_β hvecs_γ hvecs_ab hvecs_pair
    -- pts i₂ gives a non-ordinary line line[ℝ, p, pts i₂]!
    have hnot_ord := hopen_nonord (pts i₂) (hpts_s i₂) (hpts_ne_p i₂) (vecs i₂)
      hα_mid hβ_mid (hvecs_γ i₂) (hvecs_ortho_pt i₂)
    -- Extract a 3rd point z' ∈ s \ {p, pts i₂} on line[ℝ, p, pts i₂]!
    have hex_z' : ∃ z' ∈ s, z' ≠ p ∧ z' ≠ pts i₂ ∧ z' ∈ line[ℝ, p, pts i₂] := by
      by_contra hno
      push Not at hno
      apply hnot_ord
      unfold ordinaryLines
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product]
      refine ⟨⟨(p, pts i₂), ⟨⟨hps, hpts_s i₂⟩, (hpts_ne_p i₂).symm⟩, rfl⟩, ?_⟩
      have hfilt : (s.filter fun z => z ∈ line[ℝ, p, pts i₂]) = {p, pts i₂} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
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
    -- vecs i₂ is proportional to cross3 (lift3 p) (lift3 (pts i₂)), so dot3 (lift3 z') (vecs i₂) = 0!
    have hp_vi2 : dot3 (lift3 p) (vecs i₂) = 0 := by
      have := hvecs_γ i₂; dsimp [γ] at this; rw [dot3_smul3_left] at this
      exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sp)
    have hvi2_ne : vecs i₂ ≠ ⟨0, 0, 0⟩ := fun h0 => by rw [h0] at hα_mid; simp [dot3] at hα_mid
    obtain ⟨cm, _, hvi2_eq⟩ :=
      eq_smul3_cross3_of_ortho (hpts_ne_p i₂).symm hvi2_ne hp_vi2 (hvecs_ortho_pt i₂)
    have hz'_cr0 : dot3 (lift3 z') (cross3 (lift3 p) (lift3 (pts i₂))) = 0 :=
      (mem_line_iff_dot3_cross3_eq_zero (hpts_ne_p i₂).symm).mp hz'_line
    have hz'_vi2 : dot3 (lift3 z') (vecs i₂) = 0 := by
      rw [hvi2_eq, dot3_smul3_right, hz'_cr0, mul_zero]
    -- Also dot3 (lift3 z') xstar ≠ 0 (else z' = pts i₂!) and dot3 (lift3 z') (smul3 c₁ (vecs i₁)) ≠ 0 (else z' = p!)
    have hz'_xstar : dot3 (lift3 z') xstar ≠ 0 := by
      intro h0
      have hvixstar : cross3 (vecs i₂) xstar ≠ ⟨0, 0, 0⟩ := by
        intro hcr_x
        have hγ_xstar_pos : 0 < dot3 γ xstar := hxstar_in.2.2.2
        have hx_ne : xstar ≠ ⟨0, 0, 0⟩ := fun h => by
          rw [h] at hγ_xstar_pos; simp [dot3] at hγ_xstar_pos
        have heq_x := eq_smul3_of_cross3_eq_zero hcr_x hx_ne
        have hγ0 : dot3 γ (vecs i₂) = (dot3 (vecs i₂) xstar / dot3 xstar xstar) * dot3 γ xstar := by
          conv_lhs => rw [heq_x]
          rw [dot3_smul3_right]
        rw [hvecs_γ i₂] at hγ0
        rcases mul_eq_zero.mp hγ0.symm with hdiv0 | hγx0
        · rw [hdiv0] at heq_x; have : vecs i₂ = ⟨0, 0, 0⟩ := by rw [heq_x]; ext <;> simp [smul3]
          exact hvi2_ne this
        · linarith
      exact hz'm (eq_of_lift3_ortho_pair hvixstar hz'_vi2 h0 (hvecs_ortho_pt i₂) (hpts_xstar i₂))
    let v₁' := smul3 c₁ (vecs i₁)
    let v₃' := smul3 c₃ (vecs i₃)
    have hz'_v1 : dot3 (lift3 z') v₁' ≠ 0 := by
      intro h0
      dsimp [v₁'] at h0; rw [dot3_smul3_right] at h0
      have hz'_1 : dot3 (lift3 z') (vecs i₁) = 0 := (mul_eq_zero.mp h0).resolve_left (ne_of_gt hc₁)
      have hp_1 : dot3 (lift3 p) (vecs i₁) = 0 := by
        have := hvecs_γ i₁; dsimp [γ] at this; rw [dot3_smul3_left] at this
        exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sp)
      exact hz'p (eq_of_lift3_ortho_pair (hvecs_pair i₁ i₂ hi21.symm) hz'_1 hz'_vi2 hp_1 hp_vi2)
    obtain ⟨x', hzx'0, hcomb, _hα', _hβ', _hab', _hγ', _hlt⟩ :=
      barycentric_three_clause_descent hxstar_in.1 hxstar_in.2.1 hxstar_in.2.2.2
        (by rw [dot3_smul3_right]; exact mul_nonneg (le_of_lt hc₁) (hvecs_α i₁))
        (by rw [dot3_smul3_right]; exact mul_nonneg (le_of_lt hc₁) (hvecs_β i₁))
        (by rw [dot3_smul3_right, hvecs_γ i₁, mul_zero])
        (by rw [dot3_smul3_right, dot3_smul3_right]; have := hvecs_ab i₁; nlinarith)
        (by rw [dot3_smul3_right]; exact mul_nonneg (le_of_lt hc₃) (hvecs_α i₃))
        (by rw [dot3_smul3_right]; exact mul_nonneg (le_of_lt hc₃) (hvecs_β i₃))
        (by rw [dot3_smul3_right, hvecs_γ i₃, mul_zero])
        (by rw [dot3_smul3_right, dot3_smul3_right]; have := hvecs_ab i₃; nlinarith)
        ht0 ht1 hmid_eq hz'_vi2 hz'_v1 hz'_xstar
    rcases hcomb with ⟨a, b, ha, hb, hx'_eq⟩ | ⟨a, b, ha, hb, hx'_eq⟩
    · have hd0 : dot3 (lift3 (pts i₁)) x' = 0 := by
        rw [hx'_eq, dot3_linComb3_right, dot3_smul3_right, hvecs_ortho_pt i₁, hpts_xstar i₁]; ring
      have hzd_ne : z' ≠ pts i₁ := fun h => by
        subst h; dsimp [v₁'] at hz'_v1; rw [dot3_smul3_right, hvecs_ortho_pt i₁, mul_zero] at hz'_v1
        exact hz'_v1 rfl
      exact hno_lower z' (pts i₁) v₁' a b hz's (hpts_s i₁) hzd_ne
        (by rw [dot3_smul3_right]; exact mul_nonneg (le_of_lt hc₁) (hvecs_α i₁))
        (by rw [dot3_smul3_right]; exact mul_nonneg (le_of_lt hc₁) (hvecs_β i₁))
        (by rw [dot3_smul3_right, hvecs_γ i₁, mul_zero])
        (by rw [dot3_smul3_right, dot3_smul3_right]; have := hvecs_ab i₁; nlinarith)
        ha hb (hx'_eq ▸ hzx'0) (hx'_eq ▸ hd0)
    · have hd0 : dot3 (lift3 (pts i₃)) x' = 0 := by
        rw [hx'_eq, dot3_linComb3_right, dot3_smul3_right, hvecs_ortho_pt i₃, hpts_xstar i₃]; ring
      have hzd_ne : z' ≠ pts i₃ := fun h => by
        subst h
        have hp_3 : dot3 (lift3 p) (vecs i₃) = 0 := by
          have := hvecs_γ i₃; dsimp [γ] at this; rw [dot3_smul3_left] at this
          exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sp)
        exact hz'p (eq_of_lift3_ortho_pair (hvecs_pair i₃ i₂ hi23.symm)
          (hvecs_ortho_pt i₃) hz'_vi2 hp_3 hp_vi2)
      exact hno_lower z' (pts i₃) v₃' a b hz's (hpts_s i₃) hzd_ne
        (by rw [dot3_smul3_right]; exact mul_nonneg (le_of_lt hc₃) (hvecs_α i₃))
        (by rw [dot3_smul3_right]; exact mul_nonneg (le_of_lt hc₃) (hvecs_β i₃))
        (by rw [dot3_smul3_right, hvecs_γ i₃, mul_zero])
        (by rw [dot3_smul3_right, dot3_smul3_right]; have := hvecs_ab i₃; nlinarith)
        ha hb (hx'_eq ▸ hzx'0) (hx'_eq ▸ hd0)
  -- Step 2: Deduce line[ℝ, u, w] ∈ ordinaryLines s!
  have hline_ord : line[ℝ, u, w] ∈ ordinaryLines s := by
    unfold ordinaryLines
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product]
    refine ⟨⟨(u, w), ⟨⟨hus, hws⟩, huw⟩, rfl⟩, ?_⟩
    have hfilt : (s.filter fun t => t ∈ line[ℝ, u, w]) = {u, w} := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hts, ht_mem⟩
        by_cases htu : t = u
        · exact Or.inl htu
        · by_cases htw : t = w
          · exact Or.inr htw
          · exact (hord t hts htu htw ((mem_line_iff_dot3_cross3_eq_zero huw).mp ht_mem)).elim
      · rintro (ht1 | ht2)
        · rw [ht1]; exact ⟨hus, left_mem_affineSpan_pair ℝ u w⟩
        · rw [ht2]; exact ⟨hws, right_mem_affineSpan_pair ℝ u w⟩
    rw [hfilt, Finset.card_pair huw]
  -- Step 3: Deduce IsLineAttached s p line[ℝ, u, w] via isLineAttached_of_ray_nonneg!
  have hp_wu : dot3 (lift3 p) wu = 0 := by
    rw [dot3_smul3_left] at hγwu
    exact (mul_eq_zero.mp hγwu).resolve_left (sgnR_ne_zero sp)
  have hp_ww : dot3 (lift3 p) ww = 0 := by
    rw [dot3_smul3_left] at hγww
    exact (mul_eq_zero.mp hγww).resolve_left (sgnR_ne_zero sp)
  have hwu_ne : wu ≠ ⟨0, 0, 0⟩ := fun h0 => by rw [h0] at habwu; simp [dot3] at habwu
  have hww_ne : ww ≠ ⟨0, 0, 0⟩ := fun h0 => by rw [h0] at habww; simp [dot3] at habww
  obtain ⟨cu, hcu_ne, hwu_eq⟩ := eq_smul3_cross3_of_ortho hpu.symm hwu_ne hwu0 hp_wu
  obtain ⟨cw, hcw_ne, hww_eq⟩ := eq_smul3_cross3_of_ortho hpw.symm hww_ne hww0 hp_ww
  refine ⟨u, hus, w, hws, huw, hxstar_in, hline_ord,
    isLineAttached_of_ray_nonneg hus hws hps huw hpu hpw hord
      hsx_ne hxstar_eq hcu_ne hwu_eq hcw_ne hww_eq fun t hts htu htw htp => ?_⟩
  let ut := orientPos (lift3 t) xstar
  have htx_ne : dot3 (lift3 t) xstar ≠ 0 := by
    dsimp only [xstar]; rw [hxstar_eq, dot3_smul3_right]
    exact mul_ne_zero hsx_ne (hord t hts htu htw)
  have hut_xstar : 0 < dot3 ut xstar := dot3_orientPos_pos htx_ne
  obtain ⟨σt, hσt_pm, hut_eq⟩ := orientPos_eq_smul3 (lift3 t) xstar
  have hσt_ne : σt ≠ 0 := by rcases hσt_pm with rfl | rfl <;> norm_num
  constructor
  · by_contra hneg
    have hlt : dot3 ut wu < 0 := lt_of_not_ge hneg
    let a := dot3 ut xstar
    let b := -dot3 ut wu
    have ha : 0 < a := hut_xstar
    have hb : 0 < b := by dsimp [b]; linarith
    have ht_zero : dot3 (lift3 t) (linComb3 a wu b xstar) = 0 := by
      have hut_zero : dot3 ut (linComb3 a wu b xstar) = 0 := by
        rw [dot3_linComb3_right]; dsimp [a, b]; ring
      dsimp only [ut] at hut_zero
      rw [hut_eq, dot3_smul3_left] at hut_zero
      exact (mul_eq_zero.mp hut_zero).resolve_left hσt_ne
    have hu_zero : dot3 (lift3 u) (linComb3 a wu b xstar) = 0 := by
      rw [dot3_linComb3_right, hwu0, huxstar]; ring
    exact hno_lower t u wu a b hts hus htu hαwu hβwu hγwu habwu ha hb ht_zero hu_zero
  · by_contra hneg
    have hlt : dot3 ut ww < 0 := lt_of_not_ge hneg
    let a := dot3 ut xstar
    let b := -dot3 ut ww
    have ha : 0 < a := hut_xstar
    have hb : 0 < b := by dsimp [b]; linarith
    have ht_zero : dot3 (lift3 t) (linComb3 a ww b xstar) = 0 := by
      have hut_zero : dot3 ut (linComb3 a ww b xstar) = 0 := by
        rw [dot3_linComb3_right]; dsimp [a, b]; ring
      dsimp only [ut] at hut_zero
      rw [hut_eq, dot3_smul3_left] at hut_zero
      exact (mul_eq_zero.mp hut_zero).resolve_left hσt_ne
    have hw_zero : dot3 (lift3 w) (linComb3 a ww b xstar) = 0 := by
      rw [dot3_linComb3_right, hww0, hwxstar]; ring
    exact hno_lower t w ww a b hts hws htw hαww hβww hγww habww ha hb ht_zero hw_zero

end Erdos210

