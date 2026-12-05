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
public import Erdos210.Lemma57

@[expose] public section

/-!
# Erdős Problem 210: Felsner Lemma 5.8 & Final Resolution of `lower_bound`, `parts.i`, `parts.ii`
-/

namespace Erdos210

open EuclideanGeometry Filter Asymptotics
open scoped BigOperators Classical

/-! ### 1. Distinctness Helper Across Opposite `γ`-Hemispheres `(α, β, γ)` vs `(α, β, -γ)` -/

private lemma line_ne_of_opp_gamma {s : Finset ℝ²} {u₁ w₁ u₂ w₂ : ℝ²} {α β γ : Vec3}
    (hu₁ : u₁ ∈ s) (hw₁ : w₁ ∈ s) (huw₁ : u₁ ≠ w₁)
    (hu₂ : u₂ ∈ s) (hw₂ : w₂ ∈ s) (huw₂ : u₂ ≠ w₂)
    (hord₁ : line[ℝ, u₁, w₁] ∈ ordinaryLines s)
    (hx1 : InConeSharp α β γ (orientPos (cross3 (lift3 u₁) (lift3 w₁)) γ))
    (hx2 : InConeSharp α β (smul3 (-1) γ)
      (orientPos (cross3 (lift3 u₂) (lift3 w₂)) (smul3 (-1) γ))) :
    line[ℝ, u₁, w₁] ≠ line[ℝ, u₂, w₂] := by
  intro heq
  have hγ1_ne : dot3 γ (cross3 (lift3 u₁) (lift3 w₁)) ≠ 0 := by
    intro h0
    have hpos := hx1.2.2.2
    obtain ⟨σ, _, hor⟩ := orientPos_eq_smul3 (cross3 (lift3 u₁) (lift3 w₁)) γ
    change 0 < dot3 γ (orientPos (cross3 (lift3 u₁) (lift3 w₁)) γ) at hpos
    rw [hor, dot3_smul3_right, h0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hv := orientPos_eq_of_ordinary_line_eq hu₁ hw₁ huw₁ hu₂ hw₂ huw₂ hord₁ hγ1_ne heq
  -- Note orientPos v (-γ) = smul3 (-1) (orientPos v γ)!
  have hor_neg : orientPos (cross3 (lift3 u₂) (lift3 w₂)) (smul3 (-1) γ) =
      smul3 (-1) (orientPos (cross3 (lift3 u₂) (lift3 w₂)) γ) := by
    let v := cross3 (lift3 u₂) (lift3 w₂)
    have hv_ne : dot3 v γ ≠ 0 := by
      intro h0
      have hpos := hx1.2.2.2
      change 0 < dot3 γ (orientPos (cross3 (lift3 u₁) (lift3 w₁)) γ) at hpos
      rw [hv] at hpos
      obtain ⟨σ, _, hor⟩ := orientPos_eq_smul3 v γ
      rw [hor, dot3_smul3_right, dot3_comm, h0, mul_zero] at hpos
      exact lt_irrefl 0 hpos
    unfold orientPos
    rw [dot3_smul3_right]
    change (if 0 < -1 * dot3 v γ then v else smul3 (-1) v) =
      smul3 (-1) (if 0 < dot3 v γ then v else smul3 (-1) v)
    by_cases hp : 0 < dot3 v γ
    · have hn : ¬ (0 < -1 * dot3 v γ) := by linarith
      simp only [hp, hn, ↓reduceIte]
    · have hlt : dot3 v γ < 0 := lt_of_le_of_ne (le_of_not_gt hp) hv_ne
      have hp' : 0 < -1 * dot3 v γ := by linarith
      simp only [hp, hp', ↓reduceIte]; ext <;> dsimp [smul3] <;> ring
  rcases hx2 with ⟨h2α, h2β, h2sum, _⟩
  rw [hor_neg, ← hv, dot3_smul3_right, dot3_smul3_right] at h2sum
  have h1sum := hx1.2.2.1
  linarith

/-! ### 2. Felsner Lemma 5.8 (`1` Ordinary Line Through `p` ⇒ `≥ 2` Attached Ordinary Lines) -/

theorem lemma_5_8_row {s : Finset ℝ²} {p : ℝ²}
    (hn : 3 ≤ s.card) (hps : p ∈ s)
    (hpencil : 3 ≤ (pencilLines s p).card)
    (hinc1 : ((ordinaryLines s).filter (fun L => p ∈ L)).card = 1) :
    2 ≤ ((ordinaryLines s).filter (fun L => IsLineAttached s p L)).card := by
  obtain ⟨L_ord, hL_ord_eq⟩ := Finset.card_eq_one.mp hinc1
  have hL_ord_mem : L_ord ∈ (ordinaryLines s).filter (fun L => p ∈ L) :=
    hL_ord_eq ▸ Finset.mem_singleton_self L_ord
  rcases Finset.mem_filter.mp hL_ord_mem with ⟨hL_ord_in, hp_in_Lord⟩
  -- Extract q₀ ∈ s \ {p} such that L_ord = line[ℝ, p, q₀] and s.filter (· ∈ L_ord) = {p, q₀}!
  have hL_ord' : L_ord ∈ (((s ×ˢ s).filter fun q => q.1 ≠ q.2).image fun q => line[ℝ, q.1, q.2]).filter
      fun L => (s.filter fun q => q ∈ L).card = 2 := by simpa [ordinaryLines] using hL_ord_in
  obtain ⟨⟨a₀, b₀⟩, _, hLab⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hL_ord').1
  have hcard2_Lord : (s.filter fun q => q ∈ L_ord).card = 2 := (Finset.mem_filter.mp hL_ord').2
  obtain ⟨u₀, w₀, huw₀, hfilt_Lord⟩ := Finset.card_eq_two.mp hcard2_Lord
  have hp_filt : p ∈ s.filter (fun q => q ∈ L_ord) := Finset.mem_filter.mpr ⟨hps, hp_in_Lord⟩
  rw [hfilt_Lord] at hp_filt
  have hex_q0 : ∃ q₀ ∈ s, q₀ ≠ p ∧ L_ord = line[ℝ, p, q₀] ∧
      s.filter (fun q => q ∈ line[ℝ, p, q₀]) = {p, q₀} := by
    rcases Finset.mem_insert.mp hp_filt with hp_u | hp_w
    · have hw_mem : w₀ ∈ s.filter (fun q => q ∈ L_ord) :=
        hfilt_Lord ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₀)
      rcases Finset.mem_filter.mp hw_mem with ⟨hw₀s, hw₀L⟩
      have hwp : w₀ ≠ p := fun h => huw₀ (hp_u.symm.trans h.symm)
      have hLeq : line[ℝ, p, w₀] = L_ord := by
        rw [← hLab] at hp_in_Lord hw₀L ⊢
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp_in_Lord hw₀L hwp.symm
      refine ⟨w₀, hw₀s, hwp, hLeq.symm, ?_⟩
      rw [hLeq, hfilt_Lord, ← hp_u]
    · have hpw : p = w₀ := Finset.mem_singleton.mp hp_w
      have hu_mem : u₀ ∈ s.filter (fun q => q ∈ L_ord) :=
        hfilt_Lord ▸ Finset.mem_insert_self u₀ _
      rcases Finset.mem_filter.mp hu_mem with ⟨hu₀s, hu₀L⟩
      have hup : u₀ ≠ p := fun h => huw₀ (h.trans hpw)
      have hLeq : line[ℝ, p, u₀] = L_ord := by
        rw [← hLab] at hp_in_Lord hu₀L ⊢
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp_in_Lord hu₀L hup.symm
      refine ⟨u₀, hu₀s, hup, hLeq.symm, ?_⟩
      rw [hLeq, hfilt_Lord, ← hpw]
      ext x; simp [or_comm]
  obtain ⟨q₀, hq₀s, hq₀p, hLord_def, hfilt_pq0⟩ := hex_q0
  have hLord_ord : line[ℝ, p, q₀] ∈ ordinaryLines s := hLord_def ▸ hL_ord_in
  have hnonord_other : ∀ m ∈ s, m ≠ p → line[ℝ, p, m] ≠ line[ℝ, p, q₀] →
      line[ℝ, p, m] ∉ ordinaryLines s := by
    intro m _ _ hne_L hord_m
    have hm_in : line[ℝ, p, m] ∈ (ordinaryLines s).filter (fun L => p ∈ L) :=
      Finset.mem_filter.mpr ⟨hord_m, left_mem_affineSpan_pair ℝ p m⟩
    rw [hL_ord_eq, Finset.mem_singleton, hLord_def] at hm_in
    exact hne_L hm_in
  have hk_not_pq0 : ∀ k ∈ s, k ≠ p → k ≠ q₀ →
      dot3 (lift3 p) (cross3 (lift3 q₀) (lift3 k)) ≠ 0 := by
    intro k hks hkp hkq0 h0
    have hcr : dot3 (lift3 k) (cross3 (lift3 p) (lift3 q₀)) = 0 := by
      dsimp [dot3, cross3] at h0 ⊢; linarith
    have hk_on : k ∈ line[ℝ, p, q₀] := (mem_line_iff_dot3_cross3_eq_zero hq₀p.symm).mpr hcr
    have hk_in : k ∈ ({p, q₀} : Finset ℝ²) := hfilt_pq0 ▸ Finset.mem_filter.mpr ⟨hks, hk_on⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk_in
    rcases hk_in with hk1 | hk2
    · exact hkp hk1
    · exact hkq0 hk2
  -- Choose generic W and minimize |dot3 (lift3 p) (chartPt W q₀ k)| over k ∈ (s.erase p).erase q₀!
  obtain ⟨W, hW⟩ := exists_generic_W s
  let remK : Finset ℝ² := (s.erase p).erase q₀
  have hrem_ne : remK.Nonempty := by
    apply Finset.card_pos.mp
    have hq0_er : q₀ ∈ s.erase p := Finset.mem_erase.mpr ⟨hq₀p, hq₀s⟩
    rw [Finset.card_erase_of_mem hq0_er, Finset.card_erase_of_mem hps]
    omega
  obtain ⟨k₀, hk₀_mem, hmin_k⟩ :=
    Finset.exists_min_image remK (fun k => |dot3 (lift3 p) (chartPt W q₀ k)|) hrem_ne
  have hk₀q₀ : k₀ ≠ q₀ := (Finset.mem_erase.mp hk₀_mem).1
  have hk₀p : k₀ ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hk₀_mem).2).1
  have hk₀s : k₀ ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hk₀_mem).2).2
  have hp_q0k0_ne : dot3 (lift3 p) (cross3 (lift3 q₀) (lift3 k₀)) ≠ 0 :=
    hk_not_pq0 k₀ hk₀s hk₀p hk₀q₀
  let rv := chartPt W q₀ k₀
  let pv := chartPt W q₀ p
  let qv := chartPt W k₀ p
  have hW_rv : dot3 W rv = 1 := dot3_W_chartPt (hW q₀ hq₀s k₀ hk₀s hk₀q₀.symm)
  have hW_pv : dot3 W pv = 1 := dot3_W_chartPt (hW q₀ hq₀s p hps hq₀p)
  have hW_qv : dot3 W qv = 1 := dot3_W_chartPt (hW k₀ hk₀s p hps hk₀p)
  have hp_rv_ne : dot3 (lift3 p) rv ≠ 0 := by
    dsimp [rv, chartPt]; rw [dot3_smul3_right]
    exact mul_ne_zero (one_div_ne_zero (hW q₀ hq₀s k₀ hk₀s hk₀q₀.symm)) hp_q0k0_ne
  -- Key minimality property of (pv, rv): no c ∈ s \ {p, q₀} vanishes on (1 - s0) pv + s0 rv (0 < s0 < 1)!
  have hno_pv_rv : ∀ (c : ℝ²) (s0 : ℝ), c ∈ s → c ≠ p → c ≠ q₀ →
      0 < s0 → s0 < 1 → dot3 (lift3 c) (linComb3 (1 - s0) pv s0 rv) = 0 → False := by
    intro c s0 hcs hcp hcq0 hs0 hs1 hc0
    let x' := linComb3 (1 - s0) pv s0 rv
    have hWx' : dot3 W x' = 1 := by dsimp [x']; rw [dot3_linComb3_right, hW_pv, hW_rv]; ring
    have hq0_x' : dot3 (lift3 q₀) x' = 0 := by
      dsimp [x']; rw [dot3_linComb3_right, dot3_lift3_left_chartPt, dot3_lift3_left_chartPt]; ring
    have hx'_eq : x' = chartPt W q₀ c :=
      eq_chartPt_of_ortho hcq0.symm (hW q₀ hq₀s c hcs hcq0.symm) hWx' hq0_x' hc0
    have hpx' : dot3 (lift3 p) x' = s0 * dot3 (lift3 p) rv := by
      dsimp [x']; rw [dot3_linComb3_right, dot3_lift3_right_chartPt]; ring
    have hc_mem : c ∈ remK := Finset.mem_erase.mpr ⟨hcq0, Finset.mem_erase.mpr ⟨hcp, hcs⟩⟩
    have hle : |dot3 (lift3 p) rv| ≤ |dot3 (lift3 p) (chartPt W q₀ c)| := hmin_k c hc_mem
    rw [← hx'_eq, hpx', abs_mul, abs_of_pos hs0] at hle
    have hp_pos : 0 < |dot3 (lift3 p) rv| := abs_pos.mpr hp_rv_ne
    nlinarith
  have hside_pv_rv : ∀ c ∈ s, c ≠ q₀ → 0 ≤ dot3 (lift3 c) pv * dot3 (lift3 c) rv := by
    intro c hcs hcq0
    by_cases hcp : c = p
    · subst hcp; rw [dot3_lift3_right_chartPt, zero_mul]
    · by_contra hneg
      have hlt : dot3 (lift3 c) pv * dot3 (lift3 c) rv < 0 := lt_of_not_ge hneg
      have hc_pv : dot3 (lift3 c) pv ≠ 0 := fun h0 => by rw [h0, zero_mul] at hlt; exact lt_irrefl 0 hlt
      have hc_rv : dot3 (lift3 c) rv ≠ 0 := fun h0 => by rw [h0, mul_zero] at hlt; exact lt_irrefl 0 hlt
      let A0 := |dot3 (lift3 c) rv|
      let B0 := |dot3 (lift3 c) pv|
      have hA0 : 0 < A0 := abs_pos.mpr hc_rv
      have hB0 : 0 < B0 := abs_pos.mpr hc_pv
      let s0 := B0 / (A0 + B0)
      have hs0 : 0 < s0 := div_pos hB0 (by linarith)
      have hs1 : s0 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have h1s0 : 1 - s0 = A0 / (A0 + B0) := by
        dsimp [s0]; have hne : A0 + B0 ≠ 0 := ne_of_gt (by linarith)
        rw [sub_eq_iff_eq_add, ← add_div, div_self hne]
      have hc0 : dot3 (lift3 c) (linComb3 (1 - s0) pv s0 rv) = 0 := by
        rw [dot3_linComb3_right, h1s0]; dsimp [s0, A0, B0]
        rcases lt_trichotomy (dot3 (lift3 c) pv) 0 with hn | hz | hp
        · have hp' : 0 < dot3 (lift3 c) rv := by nlinarith
          rw [abs_of_pos hp', abs_of_neg hn]; ring
        · exact (hc_pv hz).elim
        · have hn' : dot3 (lift3 c) rv < 0 := by nlinarith
          rw [abs_of_neg hn', abs_of_pos hp]; ring
      exact hno_pv_rv c s0 hcs hcp hcq0 hs0 hs1 hc0
  -- Orient γ, M, N:
  have hq0_qv_ne : dot3 (lift3 q₀) qv ≠ 0 := by
    dsimp [qv, chartPt]; rw [dot3_smul3_right]
    have : dot3 (lift3 q₀) (cross3 (lift3 k₀) (lift3 p)) = dot3 (lift3 p) (cross3 (lift3 q₀) (lift3 k₀)) := by
      dsimp [dot3, cross3]; ring
    rw [this]; exact mul_ne_zero (one_div_ne_zero (hW k₀ hk₀s p hps hk₀p)) hp_q0k0_ne
  have hk0_pv_ne : dot3 (lift3 k₀) pv ≠ 0 := by
    dsimp [pv, chartPt]; rw [dot3_smul3_right]
    have : dot3 (lift3 k₀) (cross3 (lift3 q₀) (lift3 p)) = -dot3 (lift3 p) (cross3 (lift3 q₀) (lift3 k₀)) := by
      dsimp [dot3, cross3]; ring
    rw [this]; exact mul_ne_zero (one_div_ne_zero (hW q₀ hq₀s p hps hq₀p)) (neg_ne_zero.mpr hp_q0k0_ne)
  let sp : Bool := decide (0 < dot3 (lift3 p) rv)
  let sq₀ : Bool := decide (0 < dot3 (lift3 q₀) qv)
  let sk₀ : Bool := decide (0 < dot3 (lift3 k₀) pv)
  let γ := smul3 (sgnR sp) (lift3 p)
  let M := smul3 (sgnR sq₀) (lift3 q₀)
  let N := smul3 (sgnR sk₀) (lift3 k₀)
  have hγ_rv : 0 < dot3 γ rv := by
    dsimp [γ, sp]; rw [dot3_smul3_left]
    by_cases h : 0 < dot3 (lift3 p) rv
    · rw [decide_eq_true h]; dsimp [sgnR]; linarith
    · rw [decide_eq_false h]; dsimp [sgnR]
      have : dot3 (lift3 p) rv < 0 := lt_of_le_of_ne (le_of_not_gt h) hp_rv_ne
      linarith
  have hM_qv : 0 < dot3 M qv := by
    dsimp [M, sq₀]; rw [dot3_smul3_left]
    by_cases h : 0 < dot3 (lift3 q₀) qv
    · rw [decide_eq_true h]; dsimp [sgnR]; linarith
    · rw [decide_eq_false h]; dsimp [sgnR]
      have : dot3 (lift3 q₀) qv < 0 := lt_of_le_of_ne (le_of_not_gt h) hq0_qv_ne
      linarith
  have hN_pv : 0 < dot3 N pv := by
    dsimp [N, sk₀]; rw [dot3_smul3_left]
    by_cases h : 0 < dot3 (lift3 k₀) pv
    · rw [decide_eq_true h]; dsimp [sgnR]; linarith
    · rw [decide_eq_false h]; dsimp [sgnR]
      have : dot3 (lift3 k₀) pv < 0 := lt_of_le_of_ne (le_of_not_gt h) hk0_pv_ne
      linarith
  -- Reusable helper: for any sign sm : Bool, α_m := smul3 (sgnR sm) (lift3 q₀) has open base
  -- free of ordinary lines through p!
  have hopen_nonord_sm : ∀ (sm sp' : Bool) (m : ℝ²) (vm : Vec3),
      m ∈ s → m ≠ p →
      0 < dot3 (smul3 (sgnR sm) (lift3 q₀)) vm →
      0 < dot3 N vm →
      dot3 (smul3 (sgnR sp') (lift3 p)) vm = 0 →
      dot3 (lift3 m) vm = 0 →
      line[ℝ, p, m] ∉ ordinaryLines s := by
    intro sm sp' m vm hms hmp hαm _hβm hγm hmv
    refine hnonord_other m hms hmp ?_
    intro hLeq
    have hm_in : m ∈ ({p, q₀} : Finset ℝ²) :=
      hfilt_pq0 ▸ Finset.mem_filter.mpr ⟨hms, hLeq ▸ right_mem_affineSpan_pair ℝ p m⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
    rcases hm_in with hm1 | hm2
    · exact hmp hm1
    · rw [← hm2, dot3_smul3_left, hmv, mul_zero] at hαm
      exact lt_irrefl 0 hαm
  -- Reusable helper: for sm : Bool, cone (smul3 (sgnR sm) (lift3 q₀), N, γ) satisfies hbase_meet
  -- via base_opp_of_side23_nonneg (since pv and rv span e2 and e3)!
  have hdet_sm : ∀ (sm sp' : Bool),
      dot3 (smul3 (sgnR sp') (lift3 p))
        (cross3 (smul3 (sgnR sm) (lift3 q₀)) N) ≠ 0 := by
    intro sm sp'; dsimp [N]
    rw [cross3_smul3_left, cross3_smul3_right, smul3_smul3, dot3_smul3_left, dot3_smul3_right]
    exact mul_ne_zero (sgnR_ne_zero sp')
      (mul_ne_zero (mul_ne_zero (sgnR_ne_zero sm) (sgnR_ne_zero sk₀)) hp_q0k0_ne)
  have hbase_side23_sm : ∀ (sm : Bool), ∀ c ∈ s, c ≠ p → ∀ x : Vec3,
      InConeSharp (smul3 (sgnR sm) (lift3 q₀)) N (smul3 (sgnR sp) (lift3 p)) x →
      dot3 (lift3 c) x = 0 →
      dot3 (lift3 c) (coneE1 (smul3 (sgnR sm) (lift3 q₀)) N (smul3 (sgnR sp) (lift3 p))) *
        dot3 (lift3 c) (coneE2 (smul3 (sgnR sm) (lift3 q₀)) N (smul3 (sgnR sp) (lift3 p))) ≤ 0 := by
    intro sm c hcs _hcp x hx hcx
    let α_m := smul3 (sgnR sm) (lift3 q₀)
    have hd : dot3 γ (cross3 α_m N) ≠ 0 := hdet_sm sm sp
    obtain ⟨c2, hc2, hpv_e2⟩ := eq_pos_smul_coneE2 hd
      (by dsimp [α_m, pv]; rw [dot3_smul3_left, dot3_lift3_left_chartPt, mul_zero]) hN_pv
      (by dsimp [γ, pv]; rw [dot3_smul3_left, dot3_lift3_right_chartPt, mul_zero])
    obtain ⟨c3, hc3, hrv_e3⟩ := eq_pos_smul_coneE3 hd
      (by dsimp [α_m, rv]; rw [dot3_smul3_left, dot3_lift3_left_chartPt, mul_zero])
      (by dsimp [N, rv]; rw [dot3_smul3_left, dot3_lift3_right_chartPt, mul_zero]) hγ_rv
    refine base_opp_of_side23_nonneg hd hx hcx ?_
    by_cases hcq : c = q₀
    · subst hcq
      have h0 : dot3 (lift3 c) (coneE2 α_m N γ) = 0 := by
        have := (coneE2_props hd).1; dsimp [α_m] at this; rw [dot3_smul3_left] at this
        exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sm)
      rw [h0, zero_mul]
    · have hpvrv : 0 ≤ dot3 (lift3 c) pv * dot3 (lift3 c) rv := hside_pv_rv c hcs hcq
      rw [hpv_e2, hrv_e3, dot3_smul3_right, dot3_smul3_right] at hpvrv
      have hpos : 0 < c2 * c3 := mul_pos hc2 hc3
      have hring : (c2 * dot3 (lift3 c) (coneE2 α_m N γ)) * (c3 * dot3 (lift3 c) (coneE3 α_m N γ)) =
          (c2 * c3) * (dot3 (lift3 c) (coneE2 α_m N γ) * dot3 (lift3 c) (coneE3 α_m N γ)) := by ring
      rw [hring] at hpvrv
      exact nonneg_of_mul_nonneg_right hpvrv hpos
  -- Reusable helper: NO ordinary pair (u, w) can have dot3 (lift3 q₀) v = 0, 0 < dot3 N v, 0 < dot3 γ v!
  have hnot_on_pv_rv : ∀ u ∈ s, ∀ w ∈ s, u ≠ w → line[ℝ, u, w] ∈ ordinaryLines s →
      let v := orientPos (cross3 (lift3 u) (lift3 w)) γ
      dot3 (lift3 q₀) v = 0 → 0 < dot3 N v → 0 < dot3 γ v → False := by
    intro u hus w hws huw hord_uw v hq0_v hN_v hγ_v
    have hd : dot3 γ (cross3 M N) ≠ 0 := hdet_sm sq₀ sp
    obtain ⟨c2, hc2, hpv_e2⟩ := eq_pos_smul_coneE2 hd
      (by dsimp [M, pv]; rw [dot3_smul3_left, dot3_lift3_left_chartPt, mul_zero]) hN_pv
      (by dsimp [γ, pv]; rw [dot3_smul3_left, dot3_lift3_right_chartPt, mul_zero])
    obtain ⟨c3, hc3, hrv_e3⟩ := eq_pos_smul_coneE3 hd
      (by dsimp [M, rv]; rw [dot3_smul3_left, dot3_lift3_left_chartPt, mul_zero])
      (by dsimp [N, rv]; rw [dot3_smul3_left, dot3_lift3_right_chartPt, mul_zero]) hγ_rv
    have hM_v : dot3 M v = 0 := by dsimp [M]; rw [dot3_smul3_left, hq0_v, mul_zero]
    have hv_dec := vec3_decomp_cone hd v
    rw [hM_v, zero_div] at hv_dec
    let a2 := (dot3 N v / dot3 N (coneE2 M N γ)) * (1 / c2)
    let a3 := (dot3 γ v / dot3 γ (coneE3 M N γ)) * (1 / c3)
    have ha2 : 0 < a2 := mul_pos (div_pos hN_v (coneE2_props hd).2.1) (one_div_pos.mpr hc2)
    have ha3 : 0 < a3 := mul_pos (div_pos hγ_v (coneE3_props hd).2.2) (one_div_pos.mpr hc3)
    have hv_lin : v = linComb3 a2 pv a3 rv := by
      have hc2_ne : c2 ≠ 0 := ne_of_gt hc2
      have hc3_ne : c3 ≠ 0 := ne_of_gt hc3
      conv_lhs => rw [hv_dec]
      conv_rhs => rw [hpv_e2, hrv_e3]
      ext <;> dsimp [linComb3, smul3, a2, a3] <;> field_simp [hc2_ne, hc3_ne] <;> ring
    -- Pick endpoint c ∈ {u, w} with c ≠ q₀!
    have hex_c : ∃ c ∈ s, c ≠ q₀ ∧ dot3 (lift3 c) v = 0 := by
      obtain ⟨σ, _, hor⟩ := orientPos_eq_smul3 (cross3 (lift3 u) (lift3 w)) γ
      by_cases huq : u = q₀
      · refine ⟨w, hws, fun hwq => huw (huq.trans hwq.symm), ?_⟩
        dsimp [v]; rw [hor, dot3_smul3_right, dot3_cross3_self_right, mul_zero]
      · refine ⟨u, hus, huq, ?_⟩
        dsimp [v]; rw [hor, dot3_smul3_right, dot3_cross3_self_left, mul_zero]
    obtain ⟨c, hcs, hcq0, hcv0⟩ := hex_c
    have hcp : c ≠ p := by
      intro h; subst h
      dsimp [γ] at hγ_v; rw [dot3_smul3_left, hcv0, mul_zero] at hγ_v
      exact lt_irrefl 0 hγ_v
    let s0 := a3 / (a2 + a3)
    have hs0 : 0 < s0 := div_pos ha3 (by linarith)
    have hs1 : s0 < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have h1s0 : 1 - s0 = a2 / (a2 + a3) := by
      dsimp [s0]; have hne : a2 + a3 ≠ 0 := ne_of_gt (by linarith)
      rw [sub_eq_iff_eq_add, ← add_div, div_self hne]
    have hc_seg : dot3 (lift3 c) (linComb3 (1 - s0) pv s0 rv) = 0 := by
      have hv_sc : linComb3 (1 - s0) pv s0 rv = smul3 (1 / (a2 + a3)) v := by
        rw [hv_lin, h1s0]; dsimp [s0]
        ext <;> dsimp [linComb3, smul3] <;> ring
      rw [hv_sc, dot3_smul3_right, hcv0, mul_zero]
    exact hno_pv_rv c s0 hcs hcp hcq0 hs0 hs1 hc_seg
  -- Check third pencil lines in I1 (dot3 M * dot3 N > 0) vs I2 (dot3 M * dot3 N < 0):
  let P1 : Prop := ∃ z ∈ s, z ≠ p ∧ line[ℝ, p, z] ≠ line[ℝ, p, q₀] ∧
    line[ℝ, p, z] ≠ line[ℝ, p, k₀] ∧ 0 < dot3 M (chartPt W z p) * dot3 N (chartPt W z p)
  let P2 : Prop := ∃ z ∈ s, z ≠ p ∧ line[ℝ, p, z] ≠ line[ℝ, p, q₀] ∧
    line[ℝ, p, z] ≠ line[ℝ, p, k₀] ∧ dot3 M (chartPt W z p) * dot3 N (chartPt W z p) < 0
  have hP1_or_P2 : P1 ∨ P2 := by
    obtain ⟨z, hzs, hzp, hzq0, hzk0⟩ := exists_third_pencil_point (a := q₀) (b := k₀) hpencil
    have hMz_ne : dot3 M (chartPt W z p) ≠ 0 := by
      intro h0; dsimp [M] at h0; rw [dot3_smul3_left] at h0
      have h1 := (mul_eq_zero.mp h0).resolve_left (sgnR_ne_zero sq₀)
      rw [chartPt_comm] at h1; unfold chartPt at h1; rw [dot3_smul3_right] at h1
      have hcr := (mul_eq_zero.mp h1).resolve_left (one_div_ne_zero (hW p hps z hzs hzp.symm))
      exact hzq0 (affineSpan_pair_eq_of_mem_of_mem_of_ne
        (left_mem_affineSpan_pair ℝ p z) ((mem_line_iff_dot3_cross3_eq_zero hzp.symm).mpr hcr) hq₀p.symm).symm
    have hNz_ne : dot3 N (chartPt W z p) ≠ 0 := by
      intro h0; dsimp [N] at h0; rw [dot3_smul3_left] at h0
      have h1 := (mul_eq_zero.mp h0).resolve_left (sgnR_ne_zero sk₀)
      rw [chartPt_comm] at h1; unfold chartPt at h1; rw [dot3_smul3_right] at h1
      have hcr := (mul_eq_zero.mp h1).resolve_left (one_div_ne_zero (hW p hps z hzs hzp.symm))
      exact hzk0 (affineSpan_pair_eq_of_mem_of_mem_of_ne
        (left_mem_affineSpan_pair ℝ p z) ((mem_line_iff_dot3_cross3_eq_zero hzp.symm).mpr hcr) hk₀p.symm).symm
    rcases lt_trichotomy (dot3 M (chartPt W z p) * dot3 N (chartPt W z p)) 0 with hlt | heq0 | hgt
    · exact Or.inr ⟨z, hzs, hzp, hzq0, hzk0, hlt⟩
    · exact (mul_ne_zero hMz_ne hNz_ne heq0).elim
    · exact Or.inl ⟨z, hzs, hzp, hzq0, hzk0, hgt⟩
  -- Helper: given (sm, sp') and z witnessing open base of (smul3 (sgnR sm) (lift3 q₀), N, smul3 (sgnR sp') (lift3 p)),
  -- conePairs is nonempty!
  have hne_from_P : ∀ (sm sp' : Bool) (z : ℝ²),
      z ∈ s → z ≠ p → line[ℝ, p, z] ≠ line[ℝ, p, q₀] →
      0 < dot3 (smul3 (sgnR sm) (lift3 q₀)) (chartPt W z p) * dot3 N (chartPt W z p) →
      (conePairs s (smul3 (sgnR sm) (lift3 q₀)) N (smul3 (sgnR sp') (lift3 p))).Nonempty := by
    intro sm sp' z hzs hzp hzq0 hprod_pos
    obtain ⟨z₂, hz₂s, hz₂p, hz12, hz₂_cr⟩ :=
      exists_third_on_nonordinary hps hzs hzp (hnonord_other z hzs hzp hzq0)
    let vz0 := chartPt W z p
    let vz : Vec3 := if 0 < dot3 N vz0 then vz0 else smul3 (-1) vz0
    have hN_vz : 0 < dot3 N vz := by
      dsimp [vz]
      by_cases h : 0 < dot3 N vz0
      · simp [h]
      · have hN0 : dot3 N vz0 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos
        have hlt : dot3 N vz0 < 0 := lt_of_le_of_ne (le_of_not_gt h) hN0
        simp only [h, ↓reduceIte, dot3_smul3_right]; linarith
    have hα_vz : 0 < dot3 (smul3 (sgnR sm) (lift3 q₀)) vz := by
      dsimp [vz]
      by_cases h : 0 < dot3 N vz0
      · simp only [h, ↓reduceIte]; nlinarith
      · have hN0 : dot3 N vz0 ≠ 0 := fun h0 => by rw [h0, mul_zero] at hprod_pos; exact lt_irrefl 0 hprod_pos
        have hlt : dot3 N vz0 < 0 := lt_of_le_of_ne (le_of_not_gt h) hN0
        have hαn : dot3 (smul3 (sgnR sm) (lift3 q₀)) vz0 < 0 := by nlinarith
        simp only [h, ↓reduceIte, dot3_smul3_right]; linarith
    have hγ_vz : dot3 (smul3 (sgnR sp') (lift3 p)) vz = 0 := by
      dsimp [vz, vz0]; split_ifs <;> simp [dot3_smul3_left, dot3_smul3_right, dot3_lift3_right_chartPt]
    have hz1_vz : dot3 (lift3 z) vz = 0 := by
      dsimp [vz, vz0]; split_ifs <;> simp [dot3_smul3_right, dot3_lift3_left_chartPt]
    have hz2_vz : dot3 (lift3 z₂) vz = 0 := by
      have hz2_0 : dot3 (lift3 z₂) vz0 = 0 := by
        dsimp [vz0]; rw [chartPt_comm]; unfold chartPt; rw [dot3_smul3_right, hz₂_cr, mul_zero]
      dsimp [vz]; split_ifs <;> simp [dot3_smul3_right, hz2_0]
    exact conePairs_nonempty_of_open_base hq₀s hk₀s (hdet_sm sm sp') hzs hz₂s hzp hz₂p hz12.symm
      hα_vz hN_vz hγ_vz hz1_vz hz2_vz
  -- Helper: when NO z has dot3 α_m (chartPt W z p) * dot3 N (chartPt W z p) < 0, ANY cone (α_m, N, γ')
  -- automatically satisfies hbase_meet!
  have hbase_from_no_opp : ∀ (sm sp' : Bool),
      (∀ z ∈ s, z ≠ p → line[ℝ, p, z] ≠ line[ℝ, p, q₀] → line[ℝ, p, z] ≠ line[ℝ, p, k₀] →
        0 ≤ dot3 (smul3 (sgnR sm) (lift3 q₀)) (chartPt W z p) * dot3 N (chartPt W z p)) →
      ∀ c ∈ s, c ≠ p → ∀ x : Vec3,
        InConeSharp (smul3 (sgnR sm) (lift3 q₀)) N (smul3 (sgnR sp') (lift3 p)) x →
        dot3 (lift3 c) x = 0 →
        dot3 (lift3 c) (coneE1 (smul3 (sgnR sm) (lift3 q₀)) N (smul3 (sgnR sp') (lift3 p))) *
          dot3 (lift3 c) (coneE2 (smul3 (sgnR sm) (lift3 q₀)) N (smul3 (sgnR sp') (lift3 p))) ≤ 0 := by
    intro sm sp' hno_opp c hcs hcp _x _hx _hcx
    let α_m := smul3 (sgnR sm) (lift3 q₀)
    let γ' := smul3 (sgnR sp') (lift3 p)
    have hd := hdet_sm sm sp'
    by_cases hcq0L : line[ℝ, p, c] = line[ℝ, p, q₀]
    · have hc_in : c ∈ ({p, q₀} : Finset ℝ²) :=
        hfilt_pq0 ▸ Finset.mem_filter.mpr ⟨hcs, hcq0L ▸ right_mem_affineSpan_pair ℝ p c⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc_in
      rcases hc_in with hc1 | hc2
      · exact (hcp hc1).elim
      · subst hc2
        have h0 : dot3 (lift3 c) (coneE2 α_m N γ') = 0 := by
          have := (coneE2_props hd).1; rw [dot3_smul3_left] at this
          exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sm)
        rw [h0, mul_zero]
    · by_cases hck0L : line[ℝ, p, c] = line[ℝ, p, k₀]
      · -- c lies on line[ℝ, p, k₀], so dot3 (lift3 c) qv = 0, and e1 is proportional to qv!
        have hc_qv : dot3 (lift3 c) qv = 0 := by
          have hc_on : c ∈ line[ℝ, p, k₀] := hck0L ▸ right_mem_affineSpan_pair ℝ p c
          have hcr := (mem_line_iff_dot3_cross3_eq_zero hk₀p.symm).mp hc_on
          dsimp [qv]; rw [chartPt_comm]; unfold chartPt; rw [dot3_smul3_right, hcr, mul_zero]
        have hqv_N : dot3 N qv = 0 := by
          dsimp [N, qv]; rw [dot3_smul3_left, dot3_lift3_left_chartPt, mul_zero]
        have hqv_g : dot3 γ' qv = 0 := by
          dsimp [γ', qv]; rw [dot3_smul3_left, dot3_lift3_right_chartPt, mul_zero]
        have he1_g : dot3 γ' (coneE1 α_m N γ') = 0 := (coneE1_props hd).2.2
        have he1_N : dot3 N (coneE1 α_m N γ') = 0 := (coneE1_props hd).2.1
        have hNG_ne : cross3 N γ' ≠ ⟨0, 0, 0⟩ := by
          intro h0
          have hg_ne : γ' ≠ ⟨0, 0, 0⟩ := fun hg => by
            have := congrArg Vec3.z hg; dsimp [γ', smul3, lift3] at this
            exact sgnR_ne_zero sp' (by linarith)
          have heq := eq_smul3_of_cross3_eq_zero h0 hg_ne
          have hpvN : dot3 N pv = (dot3 N γ' / dot3 γ' γ') * dot3 γ' pv := by
            (conv_lhs => rw [heq]); rw [dot3_smul3_left]
          have hgpv : dot3 γ' pv = 0 := by
            dsimp [γ', pv]; rw [dot3_smul3_left, dot3_lift3_right_chartPt, mul_zero]
          rw [hgpv, mul_zero] at hpvN; linarith
        have hcr_eq : cross3 (coneE1 α_m N γ') qv = ⟨0, 0, 0⟩ :=
          cross3_eq_zero_of_ortho_pair (by rw [dot3_comm]; exact he1_N)
            (by rw [dot3_comm]; exact he1_g)
            (by rw [dot3_comm]; exact hqv_N)
            (by rw [dot3_comm]; exact hqv_g) hNG_ne
        have hqv_ne : qv ≠ ⟨0, 0, 0⟩ := fun h0 => by rw [h0] at hW_qv; simp [dot3] at hW_qv
        have he1_eq := eq_smul3_of_cross3_eq_zero hcr_eq hqv_ne
        rw [he1_eq, dot3_smul3_right, hc_qv, mul_zero, zero_mul]
      · -- Generic pencil line: hno_opp gives 0 ≤ dot3 α_m vc * dot3 N vc!
        have hge := hno_opp c hcs hcp hcq0L hck0L
        let vc := chartPt W c p
        have hc_vc : dot3 (lift3 c) vc = 0 := dot3_lift3_left_chartPt W c p
        have hg_vc : dot3 γ' vc = 0 := by
          dsimp [γ', vc]; rw [dot3_smul3_left, dot3_lift3_right_chartPt, mul_zero]
        have hdec : dot3 (lift3 c) vc =
            (dot3 α_m vc / dot3 α_m (coneE1 α_m N γ')) * dot3 (lift3 c) (coneE1 α_m N γ') +
            (dot3 N vc / dot3 N (coneE2 α_m N γ')) * dot3 (lift3 c) (coneE2 α_m N γ') +
            (dot3 γ' vc / dot3 γ' (coneE3 α_m N γ')) * dot3 (lift3 c) (coneE3 α_m N γ') :=
          dot3_decomp_cone hd (lift3 c) vc
        rw [hc_vc, hg_vc, zero_div, zero_mul, add_zero] at hdec
        have hα_vc_ne : dot3 α_m vc ≠ 0 := by
          intro h0; dsimp [α_m] at h0; rw [dot3_smul3_left] at h0
          have h1 := (mul_eq_zero.mp h0).resolve_left (sgnR_ne_zero sm)
          dsimp [vc] at h1; rw [chartPt_comm] at h1; unfold chartPt at h1; rw [dot3_smul3_right] at h1
          have hcr := (mul_eq_zero.mp h1).resolve_left (one_div_ne_zero (hW p hps c hcs hcp.symm))
          exact hcq0L (affineSpan_pair_eq_of_mem_of_mem_of_ne
            (left_mem_affineSpan_pair ℝ p c) ((mem_line_iff_dot3_cross3_eq_zero hcp.symm).mpr hcr) hq₀p.symm).symm
        have hN_vc_ne : dot3 N vc ≠ 0 := by
          intro h0; dsimp [N] at h0; rw [dot3_smul3_left] at h0
          have h1 := (mul_eq_zero.mp h0).resolve_left (sgnR_ne_zero sk₀)
          dsimp [vc] at h1; rw [chartPt_comm] at h1; unfold chartPt at h1; rw [dot3_smul3_right] at h1
          have hcr := (mul_eq_zero.mp h1).resolve_left (one_div_ne_zero (hW p hps c hcs hcp.symm))
          exact hck0L (affineSpan_pair_eq_of_mem_of_mem_of_ne
            (left_mem_affineSpan_pair ℝ p c) ((mem_line_iff_dot3_cross3_eq_zero hcp.symm).mpr hcr) hk₀p.symm).symm
        have hpos_prod : 0 < dot3 α_m vc * dot3 N vc :=
          lt_of_le_of_ne hge (mul_ne_zero hα_vc_ne hN_vc_ne).symm
        have hd1 : 0 < dot3 α_m (coneE1 α_m N γ') := (coneE1_props hd).1
        have hd2 : 0 < dot3 N (coneE2 α_m N γ') := (coneE2_props hd).2.1
        by_cases hm1 : dot3 (lift3 c) (coneE1 α_m N γ') = 0
        · rw [hm1, zero_mul]
        · have hrel : (dot3 α_m vc * dot3 N vc / dot3 N (coneE2 α_m N γ')) *
              (dot3 (lift3 c) (coneE1 α_m N γ') * dot3 (lift3 c) (coneE2 α_m N γ')) =
              -((dot3 α_m vc) ^ 2 / dot3 α_m (coneE1 α_m N γ')) * (dot3 (lift3 c) (coneE1 α_m N γ')) ^ 2 := by
            linear_combination (dot3 α_m vc * dot3 (lift3 c) (coneE1 α_m N γ')) * hdec.symm
          have hk_pos : 0 < dot3 α_m vc * dot3 N vc / dot3 N (coneE2 α_m N γ') := div_pos hpos_prod hd2
          have hrhs_neg : -((dot3 α_m vc) ^ 2 / dot3 α_m (coneE1 α_m N γ')) *
              (dot3 (lift3 c) (coneE1 α_m N γ')) ^ 2 < 0 := by
            have : 0 < ((dot3 α_m vc) ^ 2 / dot3 α_m (coneE1 α_m N γ')) *
                (dot3 (lift3 c) (coneE1 α_m N γ')) ^ 2 :=
              mul_pos (div_pos (sq_pos_of_ne_zero hα_vc_ne) hd1) (sq_pos_of_ne_zero hm1)
            linarith
          nlinarith
  have hneg_sm : ∀ (b0 : Bool) (v : Vec3),
      smul3 (sgnR (!b0)) v = smul3 (-1) (smul3 (sgnR b0) v) := by
    intro b0 v; cases b0 <;> (ext <;> dsimp [sgnR, smul3] <;> ring)
  -- Split into the 3 cases (P1 ∧ P2), (P1 ∧ ¬P2), (¬P1 ∧ P2)!
  by_cases hP1 : P1
  · obtain ⟨z₁, hz₁s, hz₁p, hz₁q0, _hz₁k0, hz₁_pos⟩ := hP1
    obtain ⟨u₁, hu₁s, w₁, hw₁s, huw₁, hx1_in, hL1_ord, hL1_att⟩ :=
      lemma_5_6_cone hps (hdet_sm sq₀ sp)
        (hne_from_P sq₀ sp z₁ hz₁s hz₁p hz₁q0 hz₁_pos)
        (hbase_side23_sm sq₀)
        (fun m hms hmp vm h1 h2 h3 h4 => hopen_nonord_sm sq₀ sp m vm hms hmp h1 h2 h3 h4)
    by_cases hP2 : P2
    · -- Case A: BOTH I1 and I2 contain further pencil lines => T1 = (sq₀, sk₀, sp) & T2 = (!sq₀, sk₀, sp)
      obtain ⟨z₂, hz₂s, hz₂p, hz₂q0, _hz₂k0, hz₂_neg⟩ := hP2
      have hz₂_pos' : 0 < dot3 (smul3 (sgnR (!sq₀)) (lift3 q₀)) (chartPt W z₂ p) * dot3 N (chartPt W z₂ p) := by
        rw [hneg_sm sq₀, dot3_smul3_left]; dsimp [M] at hz₂_neg; linarith
      obtain ⟨u₂, hu₂s, w₂, hw₂s, huw₂, hx2_in, hL2_ord, hL2_att⟩ :=
        lemma_5_6_cone hps (hdet_sm (!sq₀) sp)
          (hne_from_P (!sq₀) sp z₂ hz₂s hz₂p hz₂q0 hz₂_pos')
          (hbase_side23_sm (!sq₀))
          (fun m hms hmp vm h1 h2 h3 h4 => hopen_nonord_sm (!sq₀) sp m vm hms hmp h1 h2 h3 h4)
      have h12_ne : line[ℝ, u₁, w₁] ≠ line[ℝ, u₂, w₂] := by
        intro heq
        have hγ1_ne : dot3 γ (cross3 (lift3 u₁) (lift3 w₁)) ≠ 0 := by
          intro h0; have hpos := hx1_in.2.2.2
          obtain ⟨σ, _, hor⟩ := orientPos_eq_smul3 (cross3 (lift3 u₁) (lift3 w₁)) γ
          change 0 < dot3 γ (orientPos (cross3 (lift3 u₁) (lift3 w₁)) γ) at hpos
          rw [hor, dot3_smul3_right, h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
        have hv := orientPos_eq_of_ordinary_line_eq hu₁s hw₁s huw₁ hu₂s hw₂s huw₂ hL1_ord hγ1_ne heq
        let v1 := orientPos (cross3 (lift3 u₁) (lift3 w₁)) γ
        have h1_α : 0 ≤ dot3 M v1 := hx1_in.1
        have h2_α : 0 ≤ dot3 (smul3 (sgnR (!sq₀)) (lift3 q₀)) v1 := by
          have := hx2_in.1; dsimp only [γ, v1] at hv ⊢
          change 0 ≤ dot3 (smul3 (sgnR (!sq₀)) (lift3 q₀)) (orientPos (cross3 (lift3 u₂) (lift3 w₂)) (smul3 (sgnR sp) (lift3 p))) at this
          rwa [← hv] at this
        rw [hneg_sm sq₀, dot3_smul3_left] at h2_α
        have hM_v1_0 : dot3 M v1 = 0 := by dsimp only [M] at h1_α ⊢; linarith
        have hq0_v1_0 : dot3 (lift3 q₀) v1 = 0 := by
          dsimp [M] at hM_v1_0; rw [dot3_smul3_left] at hM_v1_0
          exact (mul_eq_zero.mp hM_v1_0).resolve_left (sgnR_ne_zero sq₀)
        have hN_v1_pos : 0 < dot3 N v1 := by have := hx1_in.2.2.1; change 0 < dot3 M v1 + dot3 N v1 at this; linarith
        exact hnot_on_pv_rv u₁ hu₁s w₁ hw₁s huw₁ hL1_ord hq0_v1_0 hN_v1_pos hx1_in.2.2.2
      have hsub : ({line[ℝ, u₁, w₁], line[ℝ, u₂, w₂]} : Finset (AffineSubspace ℝ ℝ²)) ⊆
          (ordinaryLines s).filter (fun L => IsLineAttached s p L) := by
        intro L hL; simp only [Finset.mem_insert, Finset.mem_singleton] at hL
        rcases hL with hL1 | hL2
        · rw [hL1]; exact Finset.mem_filter.mpr ⟨hL1_ord, hL1_att⟩
        · rw [hL2]; exact Finset.mem_filter.mpr ⟨hL2_ord, hL2_att⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair h12_ne] at hle; exact hle
    · -- Case B: P1 ∧ ¬P2 => T1 = (sq₀, sk₀, sp) & T3 = (sq₀, sk₀, !sp)
      have hno_opp1 : ∀ z ∈ s, z ≠ p → line[ℝ, p, z] ≠ line[ℝ, p, q₀] →
          line[ℝ, p, z] ≠ line[ℝ, p, k₀] → 0 ≤ dot3 M (chartPt W z p) * dot3 N (chartPt W z p) := by
        intro z hzs hzp h1 h2
        by_contra hneg
        exact hP2 ⟨z, hzs, hzp, h1, h2, lt_of_not_ge hneg⟩
      obtain ⟨u₃, hu₃s, w₃, hw₃s, huw₃, hx3_in, hL3_ord, hL3_att⟩ :=
        lemma_5_6_cone hps (hdet_sm sq₀ (!sp))
          (hne_from_P sq₀ (!sp) z₁ hz₁s hz₁p hz₁q0 hz₁_pos)
          (hbase_from_no_opp sq₀ (!sp) hno_opp1)
          (fun m hms hmp vm h1 h2 h3 h4 => hopen_nonord_sm sq₀ (!sp) m vm hms hmp h1 h2 h3 h4)
      have hx3_in' : InConeSharp M N (smul3 (-1) γ)
          (orientPos (cross3 (lift3 u₃) (lift3 w₃)) (smul3 (-1) γ)) := by
        have hg_eq : smul3 (sgnR (!sp)) (lift3 p) = smul3 (-1) γ := hneg_sm sp (lift3 p)
        simpa [M, hg_eq] using hx3_in
      have h13_ne : line[ℝ, u₁, w₁] ≠ line[ℝ, u₃, w₃] :=
        line_ne_of_opp_gamma hu₁s hw₁s huw₁ hu₃s hw₃s huw₃ hL1_ord hx1_in hx3_in'
      have hsub : ({line[ℝ, u₁, w₁], line[ℝ, u₃, w₃]} : Finset (AffineSubspace ℝ ℝ²)) ⊆
          (ordinaryLines s).filter (fun L => IsLineAttached s p L) := by
        intro L hL; simp only [Finset.mem_insert, Finset.mem_singleton] at hL
        rcases hL with hL1 | hL3
        · rw [hL1]; exact Finset.mem_filter.mpr ⟨hL1_ord, hL1_att⟩
        · rw [hL3]; exact Finset.mem_filter.mpr ⟨hL3_ord, hL3_att⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_pair h13_ne] at hle; exact hle
  · -- Case C: ¬P1 ∧ P2 => T2 = (!sq₀, sk₀, sp) & T4 = (!sq₀, sk₀, !sp)
    have hP2 : P2 := hP1_or_P2.resolve_left hP1
    obtain ⟨z₂, hz₂s, hz₂p, hz₂q0, _hz₂k0, hz₂_neg⟩ := hP2
    have hz₂_pos' : 0 < dot3 (smul3 (sgnR (!sq₀)) (lift3 q₀)) (chartPt W z₂ p) * dot3 N (chartPt W z₂ p) := by
      rw [hneg_sm sq₀, dot3_smul3_left]; dsimp [M] at hz₂_neg; linarith
    have hno_opp2 : ∀ z ∈ s, z ≠ p → line[ℝ, p, z] ≠ line[ℝ, p, q₀] →
        line[ℝ, p, z] ≠ line[ℝ, p, k₀] →
        0 ≤ dot3 (smul3 (sgnR (!sq₀)) (lift3 q₀)) (chartPt W z p) * dot3 N (chartPt W z p) := by
      intro z hzs hzp h1 h2
      by_contra hneg
      have hlt := lt_of_not_ge hneg
      rw [hneg_sm sq₀, dot3_smul3_left] at hlt
      exact hP1 ⟨z, hzs, hzp, h1, h2, by dsimp [M]; linarith⟩
    obtain ⟨u₂, hu₂s, w₂, hw₂s, huw₂, hx2_in, hL2_ord, hL2_att⟩ :=
      lemma_5_6_cone hps (hdet_sm (!sq₀) sp)
        (hne_from_P (!sq₀) sp z₂ hz₂s hz₂p hz₂q0 hz₂_pos')
        (hbase_side23_sm (!sq₀))
        (fun m hms hmp vm h1 h2 h3 h4 => hopen_nonord_sm (!sq₀) sp m vm hms hmp h1 h2 h3 h4)
    obtain ⟨u₄, hu₄s, w₄, hw₄s, huw₄, hx4_in, hL4_ord, hL4_att⟩ :=
      lemma_5_6_cone hps (hdet_sm (!sq₀) (!sp))
        (hne_from_P (!sq₀) (!sp) z₂ hz₂s hz₂p hz₂q0 hz₂_pos')
        (hbase_from_no_opp (!sq₀) (!sp) hno_opp2)
        (fun m hms hmp vm h1 h2 h3 h4 => hopen_nonord_sm (!sq₀) (!sp) m vm hms hmp h1 h2 h3 h4)
    have hx4_in' : InConeSharp (smul3 (sgnR (!sq₀)) (lift3 q₀)) N (smul3 (-1) γ)
        (orientPos (cross3 (lift3 u₄) (lift3 w₄)) (smul3 (-1) γ)) := by
      have hg_eq : smul3 (sgnR (!sp)) (lift3 p) = smul3 (-1) γ := hneg_sm sp (lift3 p)
      simpa [hg_eq] using hx4_in
    have h24_ne : line[ℝ, u₂, w₂] ≠ line[ℝ, u₄, w₄] :=
      line_ne_of_opp_gamma hu₂s hw₂s huw₂ hu₄s hw₄s huw₄ hL2_ord hx2_in hx4_in'
    have hsub : ({line[ℝ, u₂, w₂], line[ℝ, u₄, w₄]} : Finset (AffineSubspace ℝ ℝ²)) ⊆
        (ordinaryLines s).filter (fun L => IsLineAttached s p L) := by
      intro L hL; simp only [Finset.mem_insert, Finset.mem_singleton] at hL
      rcases hL with hL2 | hL4
      · rw [hL2]; exact Finset.mem_filter.mpr ⟨hL2_ord, hL2_att⟩
      · rw [hL4]; exact Finset.mem_filter.mpr ⟨hL4_ord, hL4_att⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair h24_ne] at hle; exact hle

/-! ### 3. Unconditional Kelly–Moser `3n/7` Theorem & All Three `Challenge.lean` Targets -/

private lemma card_ge_three_of_not_collinear {s : Finset ℝ²} (hncol : ¬ Collinear ℝ (s : Set ℝ²)) :
    3 ≤ s.card := by
  classical
  by_contra hlt
  have hc : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
  rcases hc with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0] at hncol
    exact hncol (by simpa using collinear_empty ℝ ℝ²)
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    exact hncol (by simpa using collinear_singleton ℝ a)
  · obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.mp h2
    exact hncol (by simpa using collinear_pair ℝ a b)

/-- **Kelly and Moser (1958, Theorem 5.9 in Felsner):**
For every finite noncollinear set `s ⊆ ℝ²`, `3 * s.card ≤ 7 * (ordinaryLines s).card`. -/
theorem kelly_moser_point_set (s : Finset ℝ²) (hncol : ¬ Collinear ℝ (s : Set ℝ²)) :
    3 * s.card ≤ 7 * (ordinaryLines s).card := by
  have hn : 3 ≤ s.card := card_ge_three_of_not_collinear hncol
  rcases pencil_dichotomy hn hncol with ⟨p, hps, u, hu_er, v, hv_er, hne_L, hcov⟩ | hpencil3
  · rcases Finset.mem_erase.mp hu_er with ⟨hup, hus⟩
    rcases Finset.mem_erase.mp hv_er with ⟨hvp, hvs⟩
    have hA_ne : ((s.erase p).filter (fun z => z ∈ line[ℝ, p, u])).Nonempty :=
      ⟨u, Finset.mem_filter.mpr ⟨hu_er, right_mem_affineSpan_pair ℝ p u⟩⟩
    have hB_ne : ((s.erase p).filter (fun z => z ∈ line[ℝ, p, v])).Nonempty :=
      ⟨v, Finset.mem_filter.mpr ⟨hv_er, right_mem_affineSpan_pair ℝ p v⟩⟩
    exact kelly_moser_of_two_lines_through_point hn hps hup.symm hvp.symm hne_L hcov hA_ne hB_ne
  · refine kelly_moser_double_count s (IsLineAttached s)
      (fun L hL => line_attached_le_four s L hL) (fun p hps => ?_)
    let inc := ((ordinaryLines s).filter (fun L => p ∈ L)).card
    let att := ((ordinaryLines s).filter (fun L => IsLineAttached s p L)).card
    change 6 ≤ 3 * inc + 2 * att
    by_cases hinc0 : inc = 0
    · have hatt3 : 3 ≤ att := lemma_5_7_row hps hncol (hpencil3 p hps) hinc0
      omega
    · by_cases hinc1 : inc = 1
      · have hatt2 : 2 ≤ att := lemma_5_8_row hn hps (hpencil3 p hps) hinc1
        omega
      · omega

private lemma exists_noncollinear_card {n : ℕ} (hn : 3 ≤ n) :
    ∃ s : Finset ℝ², s.card = n ∧ ¬ Collinear ℝ (s : Set ℝ²) := by
  classical
  let axis : Finset ℝ² := (Finset.range (n - 1)).image (fun k : ℕ => pt2 (k : ℝ) 0)
  let S : Finset ℝ² := insert (pt2 0 1) axis
  have haxis_inj : Function.Injective (fun k : ℕ => pt2 (k : ℝ) 0) := by
    intro a b h; exact Nat.cast_injective (congrArg (fun v : ℝ² => v 0) h)
  have hapex_not : pt2 0 1 ∉ axis := by
    intro hm; obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hm
    have h1 := congrArg (fun v : ℝ² => v 1) hk; simp at h1
  have hcard : S.card = n := by
    rw [Finset.card_insert_of_notMem hapex_not, Finset.card_image_of_injective _ haxis_inj,
        Finset.card_range]
    omega
  refine ⟨S, hcard, ?_⟩
  have hp0 : pt2 0 0 ∈ S := Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), by simp⟩)
  have hp1 : pt2 1 0 ∈ S := Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), by simp⟩)
  have hq : pt2 0 1 ∈ S := Finset.mem_insert_self _ _
  intro hcol
  rw [collinear_iff_of_mem (Finset.mem_coe.mpr hp0)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨t1, ht1⟩ := hv (pt2 1 0) (Finset.mem_coe.mpr hp1)
  obtain ⟨tq, htq⟩ := hv (pt2 0 1) (Finset.mem_coe.mpr hq)
  have ht1_0 : t1 * v 0 = 1 := by simpa using congrArg (fun w : ℝ² => w 0) ht1.symm
  have ht1_1 : t1 * v 1 = 0 := by simpa using congrArg (fun w : ℝ² => w 1) ht1.symm
  have htq_1 : tq * v 1 = 1 := by simpa using congrArg (fun w : ℝ² => w 1) htq.symm
  have ht1_ne : t1 ≠ 0 := fun h => by rw [h, zero_mul] at ht1_0; norm_num at ht1_0
  have hv1 : v 1 = 0 := (mul_eq_zero.mp ht1_1).resolve_left ht1_ne
  rw [hv1, mul_zero] at htq_1; norm_num at htq_1

/-- Proof of `Erdos210.erdos_210.lower_bound`: `∀ n ≥ 3, 3 * n ≤ 7 * f n`. -/
theorem lower_bound_proof : ∀ n : ℕ, 3 ≤ n → 3 * n ≤ 7 * f n := by
  intro n hn
  obtain ⟨s₀, hs₀_card, hs₀_ncol⟩ := exists_noncollinear_card hn
  have hmem : f n ∈ {m : ℕ | ∃ s : Finset ℝ²,
      s.card = n ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧ (ordinaryLines s).card = m} :=
    Nat.sInf_mem ⟨(ordinaryLines s₀).card, s₀, hs₀_card, hs₀_ncol, rfl⟩
  obtain ⟨s, hs_card, hs_ncol, hord_eq⟩ := hmem
  have hkm := kelly_moser_point_set s hs_ncol
  rw [hs_card, hord_eq] at hkm
  exact hkm

/-- Proof of `Erdos210.erdos_210.parts.i`: `Tendsto f atTop atTop`. -/
theorem parts_i_proof : Tendsto f atTop atTop := by
  rw [tendsto_atTop]
  intro m
  filter_upwards [eventually_ge_atTop (max 3 (7 * m))] with n hn
  have hb := lower_bound_proof n ((le_max_left _ _).trans hn)
  have hm := (le_max_right _ _).trans hn
  omega

/-- Proof of `Erdos210.erdos_210.parts.ii`: `(fun n : ℕ => (f n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ))`. -/
theorem parts_ii_proof : (fun n : ℕ => (f n : ℝ)) =Θ[atTop] (fun n : ℕ => (n : ℝ)) := by
  refine ⟨Asymptotics.IsBigO.of_bound 1 ?_, Asymptotics.IsBigO.of_bound 7 ?_⟩
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hu : (f n : ℝ) ≤ (n : ℝ) := by exact_mod_cast near_pencil_upper_bound n hn
    simpa using hu
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hb := lower_bound_proof n hn
    have hb' : n ≤ 7 * f n := by omega
    have hr : (n : ℝ) ≤ 7 * (f n : ℝ) := by exact_mod_cast hb'
    simpa using hr

/-! ### 4. Sharp Witness `f 7 = 3` (`Erdos210.erdos_210.variants.seven`) -/

private noncomputable def kmPt : Fin 7 → ℝ²
  | 0 => pt2 0 0
  | 1 => pt2 6 0
  | 2 => pt2 0 6
  | 3 => pt2 3 0
  | 4 => pt2 0 3
  | 5 => pt2 3 3
  | 6 => pt2 2 2

private lemma kmPt_injective : Function.Injective kmPt := by
  intro i j h
  have h0 := congrArg (fun p : ℝ² => p 0) h
  have h1 := congrArg (fun p : ℝ² => p 1) h
  fin_cases i <;> fin_cases j
  all_goals
    first
    | rfl
    | (exfalso; simp [kmPt, pt2] at h0 h1; done)
    | (exfalso; simp [kmPt, pt2] at h0 h1; norm_num at h0 h1)

private noncomputable def km7 : Finset ℝ² :=
  Finset.univ.image kmPt

private lemma km7_card : km7.card = 7 := by
  rw [km7, Finset.card_image_of_injective _ kmPt_injective, Finset.card_fin]

private lemma km7_not_collinear : ¬ Collinear ℝ (km7 : Set ℝ²) := by
  intro h
  have hne : kmPt 0 ≠ kmPt 1 := kmPt_injective.ne (by decide)
  have h0 : kmPt 0 ∈ (km7 : Set ℝ²) := Finset.mem_image_of_mem _ (Finset.mem_univ 0)
  have h1 : kmPt 1 ∈ (km7 : Set ℝ²) := Finset.mem_image_of_mem _ (Finset.mem_univ 1)
  have h2 : kmPt 2 ∈ (km7 : Set ℝ²) := Finset.mem_image_of_mem _ (Finset.mem_univ 2)
  have hm : kmPt 2 ∈ line[ℝ, kmPt 0, kmPt 1] :=
    h.mem_affineSpan_of_mem_of_ne h0 h1 h2 hne
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
  have := congrArg (fun p : ℝ² => p 1) ht
  norm_num [kmPt, pt2, AffineMap.lineMap_apply] at this

private lemma km_mem_line {i j k : Fin 7} (t : ℝ)
    (h0 : kmPt k 0 = (1 - t) * kmPt i 0 + t * kmPt j 0)
    (h1 : kmPt k 1 = (1 - t) * kmPt i 1 + t * kmPt j 1) :
    kmPt k ∈ line[ℝ, kmPt i, kmPt j] := by
  apply mem_affineSpan_pair_iff_exists_lineMap_eq.mpr
  refine ⟨t, ?_⟩
  ext r
  fin_cases r <;> simp [AffineMap.lineMap_apply] <;> linarith

private lemma km_not_ord {i j k : Fin 7} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (t : ℝ)
    (h0 : kmPt k 0 = (1 - t) * kmPt i 0 + t * kmPt j 0)
    (h1 : kmPt k 1 = (1 - t) * kmPt i 1 + t * kmPt j 1) :
    line[ℝ, kmPt i, kmPt j] ∉ ordinaryLines km7 := by
  intro hord
  have hcard : (km7.filter (fun p => p ∈ line[ℝ, kmPt i, kmPt j])).card = 2 := by
    unfold ordinaryLines at hord
    exact (Finset.mem_filter.mp hord).2
  have hsub : ({kmPt i, kmPt j, kmPt k} : Finset ℝ²) ⊆
      km7.filter (fun p => p ∈ line[ℝ, kmPt i, kmPt j]) := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    simp only [Finset.mem_filter]
    rcases hp with hp | hp | hp
    · rw [hp]; exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), left_mem_affineSpan_pair ℝ _ _⟩
    · rw [hp]; exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ j), right_mem_affineSpan_pair ℝ _ _⟩
    · rw [hp]; exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k), km_mem_line t h0 h1⟩
  have hc3 : ({kmPt i, kmPt j, kmPt k} : Finset ℝ²).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [kmPt_injective.ne hij, kmPt_injective.ne hik]),
        Finset.card_pair (kmPt_injective.ne hjk)]
  have hle := Finset.card_le_card hsub
  omega

private lemma km_kill_triple {i j k : Fin 7} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (t : ℝ)
    (h0 : kmPt k 0 = (1 - t) * kmPt i 0 + t * kmPt j 0)
    (h1 : kmPt k 1 = (1 - t) * kmPt i 1 + t * kmPt j 1) :
    (line[ℝ, kmPt i, kmPt j] ∉ ordinaryLines km7) ∧
    (line[ℝ, kmPt j, kmPt i] ∉ ordinaryLines km7) ∧
    (line[ℝ, kmPt i, kmPt k] ∉ ordinaryLines km7) ∧
    (line[ℝ, kmPt k, kmPt i] ∉ ordinaryLines km7) ∧
    (line[ℝ, kmPt j, kmPt k] ∉ ordinaryLines km7) ∧
    (line[ℝ, kmPt k, kmPt j] ∉ ordinaryLines km7) := by
  have hbase := km_not_ord hij hik hjk t h0 h1
  have hk_in : kmPt k ∈ line[ℝ, kmPt i, kmPt j] := km_mem_line t h0 h1
  have heq_ji : line[ℝ, kmPt j, kmPt i] = line[ℝ, kmPt i, kmPt j] := AffineSubspace.affineSpan_pair_comm
  have heq_ik : line[ℝ, kmPt i, kmPt k] = line[ℝ, kmPt i, kmPt j] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ℝ _ _) hk_in (kmPt_injective.ne hik)
  have heq_ki : line[ℝ, kmPt k, kmPt i] = line[ℝ, kmPt i, kmPt j] :=
    AffineSubspace.affineSpan_pair_comm.trans heq_ik
  have heq_jk : line[ℝ, kmPt j, kmPt k] = line[ℝ, kmPt i, kmPt j] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (right_mem_affineSpan_pair ℝ _ _) hk_in (kmPt_injective.ne hjk)
  have heq_kj : line[ℝ, kmPt k, kmPt j] = line[ℝ, kmPt i, kmPt j] :=
    AffineSubspace.affineSpan_pair_comm.trans heq_jk
  refine ⟨hbase, heq_ji ▸ hbase, heq_ik ▸ hbase, heq_ki ▸ hbase, heq_jk ▸ hbase, heq_kj ▸ hbase⟩

private lemma km7_ordinaryLines_le : (ordinaryLines km7).card ≤ 3 := by
  have h013 := km_kill_triple (i := 0) (j := 1) (k := 3) (by decide) (by decide) (by decide) (1 / 2)
    (by norm_num [kmPt, pt2]) (by norm_num [kmPt, pt2])
  have h024 := km_kill_triple (i := 0) (j := 2) (k := 4) (by decide) (by decide) (by decide) (1 / 2)
    (by norm_num [kmPt, pt2]) (by norm_num [kmPt, pt2])
  have h125 := km_kill_triple (i := 1) (j := 2) (k := 5) (by decide) (by decide) (by decide) (1 / 2)
    (by norm_num [kmPt, pt2]) (by norm_num [kmPt, pt2])
  have h056 := km_kill_triple (i := 0) (j := 5) (k := 6) (by decide) (by decide) (by decide) (2 / 3)
    (by norm_num [kmPt, pt2]) (by norm_num [kmPt, pt2])
  have h146 := km_kill_triple (i := 1) (j := 4) (k := 6) (by decide) (by decide) (by decide) (2 / 3)
    (by norm_num [kmPt, pt2]) (by norm_num [kmPt, pt2])
  have h236 := km_kill_triple (i := 2) (j := 3) (k := 6) (by decide) (by decide) (by decide) (2 / 3)
    (by norm_num [kmPt, pt2]) (by norm_num [kmPt, pt2])
  have hsub : ordinaryLines km7 ⊆
      {line[ℝ, kmPt 3, kmPt 4], line[ℝ, kmPt 3, kmPt 5], line[ℝ, kmPt 4, kmPt 5]} := by
    intro L hL
    have hex : ∃ a ∈ km7, ∃ b ∈ km7, a ≠ b ∧ L = line[ℝ, a, b] := by
      classical
      have hL' : L ∈ (((km7 ×ˢ km7).filter fun p => p.1 ≠ p.2).image fun p => line[ℝ, p.1, p.2]).filter
          fun L => (km7.filter fun p => p ∈ L).card = 2 := by
        simpa [ordinaryLines] using hL
      rcases Finset.mem_filter.mp hL' with ⟨himg, _⟩
      obtain ⟨⟨a, b⟩, hab_f, rfl⟩ := Finset.mem_image.mp himg
      rcases Finset.mem_filter.mp hab_f with ⟨hab_p, hab⟩
      rcases Finset.mem_product.mp hab_p with ⟨ha, hb⟩
      exact ⟨a, ha, b, hb, hab, rfl⟩
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := hex
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact (hab rfl).elim
      | exact (h013.1 hL).elim | exact (h013.2.1 hL).elim | exact (h013.2.2.1 hL).elim
      | exact (h013.2.2.2.1 hL).elim | exact (h013.2.2.2.2.1 hL).elim | exact (h013.2.2.2.2.2 hL).elim
      | exact (h024.1 hL).elim | exact (h024.2.1 hL).elim | exact (h024.2.2.1 hL).elim
      | exact (h024.2.2.2.1 hL).elim | exact (h024.2.2.2.2.1 hL).elim | exact (h024.2.2.2.2.2 hL).elim
      | exact (h125.1 hL).elim | exact (h125.2.1 hL).elim | exact (h125.2.2.1 hL).elim
      | exact (h125.2.2.2.1 hL).elim | exact (h125.2.2.2.2.1 hL).elim | exact (h125.2.2.2.2.2 hL).elim
      | exact (h056.1 hL).elim | exact (h056.2.1 hL).elim | exact (h056.2.2.1 hL).elim
      | exact (h056.2.2.2.1 hL).elim | exact (h056.2.2.2.2.1 hL).elim | exact (h056.2.2.2.2.2 hL).elim
      | exact (h146.1 hL).elim | exact (h146.2.1 hL).elim | exact (h146.2.2.1 hL).elim
      | exact (h146.2.2.2.1 hL).elim | exact (h146.2.2.2.2.1 hL).elim | exact (h146.2.2.2.2.2 hL).elim
      | exact (h236.1 hL).elim | exact (h236.2.1 hL).elim | exact (h236.2.2.1 hL).elim
      | exact (h236.2.2.2.1 hL).elim | exact (h236.2.2.2.2.1 hL).elim | exact (h236.2.2.2.2.2 hL).elim
      | (simp only [Finset.mem_insert, Finset.mem_singleton]
         first
         | exact Or.inl rfl
         | exact Or.inr (Or.inl rfl)
         | exact Or.inr (Or.inr rfl)
         | exact Or.inl AffineSubspace.affineSpan_pair_comm
         | exact Or.inr (Or.inl AffineSubspace.affineSpan_pair_comm)
         | exact Or.inr (Or.inr AffineSubspace.affineSpan_pair_comm))
  exact (Finset.card_le_card hsub).trans Finset.card_le_three

/-- Proof of `Erdos210.erdos_210.variants.seven`: `f 7 = 3`, combining the general Kelly-Moser
lower bound `3 * 7 ≤ 7 * f 7` with the 7-point Kelly-Moser upper-bound configuration `km7`. -/
theorem variants_seven_proof : f 7 = 3 := by
  have hlow : 3 * 7 ≤ 7 * f 7 := lower_bound_proof 7 (by omega)
  have hup : f 7 ≤ (ordinaryLines km7).card :=
    csInf_le ⟨0, fun _ _ => Nat.zero_le _⟩ ⟨km7, km7_card, km7_not_collinear, rfl⟩
  have hle3 : f 7 ≤ 3 := hup.trans km7_ordinaryLines_le
  omega

end Erdos210
