/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos210.Defs
public import Erdos210.KellyMoserCore
public import Erdos210.ConeGlue
public import Erdos210.ConeBasis

@[expose] public section

namespace Erdos210

open EuclideanGeometry
open scoped BigOperators

/-! ### 5. Base Intersections, Side-Free Criteria & Universal Cone Nonemptiness -/

lemma exists_base_inter_of_opp {α β γ M : Vec3} (hdet : dot3 γ (cross3 α β) ≠ 0)
    (hopp : dot3 M (coneE1 α β γ) * dot3 M (coneE2 α β γ) ≤ 0) :
    ∃ w : Vec3, dot3 M w = 0 ∧
      0 ≤ dot3 α w ∧ 0 ≤ dot3 β w ∧ dot3 γ w = 0 ∧ 0 < dot3 α w + dot3 β w := by
  have he1 := coneE1_props hdet
  have he2 := coneE2_props hdet
  by_cases h1 : dot3 M (coneE1 α β γ) = 0
  · refine ⟨coneE1 α β γ, h1, le_of_lt he1.1, le_of_eq he1.2.1.symm, he1.2.2, ?_⟩
    linarith [he1.1, he1.2.1]
  · by_cases h2 : dot3 M (coneE2 α β γ) = 0
    · refine ⟨coneE2 α β γ, h2, le_of_eq he2.1.symm, le_of_lt he2.2.1, he2.2.2, ?_⟩
      linarith [he2.1, he2.2.1]
    · have hlt : dot3 M (coneE1 α β γ) * dot3 M (coneE2 α β γ) < 0 :=
        lt_of_le_of_ne hopp (mul_ne_zero h1 h2)
      let a := |dot3 M (coneE2 α β γ)|
      let b := |dot3 M (coneE1 α β γ)|
      have ha : 0 < a := abs_pos.mpr h2
      have hb : 0 < b := abs_pos.mpr h1
      let w := linComb3 a (coneE1 α β γ) b (coneE2 α β γ)
      have hαw : dot3 α w = a * dot3 α (coneE1 α β γ) := by
        rw [dot3_linComb3_right, he2.1]; ring
      have hβw : dot3 β w = b * dot3 β (coneE2 α β γ) := by
        rw [dot3_linComb3_right, he1.2.1]; ring
      have hγw : dot3 γ w = 0 := by
        rw [dot3_linComb3_right, he1.2.2, he2.2.2]; ring
      have hMw : dot3 M w = 0 := by
        rw [dot3_linComb3_right]
        dsimp [a, b]
        rcases lt_trichotomy (dot3 M (coneE1 α β γ)) 0 with hn | hz | hp
        · have hp2 : 0 < dot3 M (coneE2 α β γ) := by nlinarith
          rw [abs_of_pos hp2, abs_of_neg hn]; ring
        · exact (h1 hz).elim
        · have hn2 : dot3 M (coneE2 α β γ) < 0 := by nlinarith
          rw [abs_of_neg hn2, abs_of_pos hp]; ring
      refine ⟨w, hMw, ?_, ?_, hγw, ?_⟩
      · rw [hαw]; exact mul_nonneg (le_of_lt ha) (le_of_lt he1.1)
      · rw [hβw]; exact mul_nonneg (le_of_lt hb) (le_of_lt he2.2.1)
      · rw [hαw, hβw]; exact add_pos (mul_pos ha he1.1) (mul_pos hb he2.2.1)

lemma base_opp_of_side23_nonneg {α β γ M x : Vec3} (hdet : dot3 γ (cross3 α β) ≠ 0)
    (hx : InConeSharp α β γ x) (hMx : dot3 M x = 0)
    (hside23 : 0 ≤ dot3 M (coneE2 α β γ) * dot3 M (coneE3 α β γ)) :
    dot3 M (coneE1 α β γ) * dot3 M (coneE2 α β γ) ≤ 0 := by
  rcases hx with ⟨hαx, hβx, habx, hγx⟩
  have hdec := dot3_decomp_cone hdet M x
  rw [hMx] at hdec
  have hd1 : 0 < dot3 α (coneE1 α β γ) := (coneE1_props hdet).1
  have hd2 : 0 < dot3 β (coneE2 α β γ) := (coneE2_props hdet).2.1
  have hd3 : 0 < dot3 γ (coneE3 α β γ) := (coneE3_props hdet).2.2
  let c1 := dot3 α x / dot3 α (coneE1 α β γ)
  let c2 := dot3 β x / dot3 β (coneE2 α β γ)
  let c3 := dot3 γ x / dot3 γ (coneE3 α β γ)
  have hc1 : 0 ≤ c1 := div_nonneg hαx (le_of_lt hd1)
  have hc2 : 0 ≤ c2 := div_nonneg hβx (le_of_lt hd2)
  have hc3 : 0 < c3 := div_pos hγx hd3
  change 0 = c1 * dot3 M (coneE1 α β γ) + c2 * dot3 M (coneE2 α β γ) + c3 * dot3 M (coneE3 α β γ) at hdec
  by_cases hm2 : dot3 M (coneE2 α β γ) = 0
  · rw [hm2, mul_zero]
  · by_cases hm1 : dot3 M (coneE1 α β γ) = 0
    · rw [hm1, zero_mul]
    · by_cases hc1_0 : c1 = 0
      · have hα0 : dot3 α x = 0 := (div_eq_zero_iff.mp hc1_0).resolve_right (ne_of_gt hd1)
        have hβp : 0 < dot3 β x := by linarith
        have hc2_p : 0 < c2 := div_pos hβp hd2
        rw [hc1_0, zero_mul, zero_add] at hdec
        exfalso
        have hrel : c3 * (dot3 M (coneE2 α β γ) * dot3 M (coneE3 α β γ)) =
            -c2 * (dot3 M (coneE2 α β γ)) ^ 2 := by
          calc c3 * (dot3 M (coneE2 α β γ) * dot3 M (coneE3 α β γ))
              = dot3 M (coneE2 α β γ) * (c3 * dot3 M (coneE3 α β γ)) := by ring
            _ = dot3 M (coneE2 α β γ) * (-c2 * dot3 M (coneE2 α β γ)) := by
              congr 1; linarith
            _ = -c2 * (dot3 M (coneE2 α β γ)) ^ 2 := by ring
        have hsq : 0 < (dot3 M (coneE2 α β γ)) ^ 2 := sq_pos_of_ne_zero hm2
        nlinarith
      · have hc1_p : 0 < c1 := lt_of_le_of_ne hc1 (Ne.symm hc1_0)
        have hprod : c1 * (dot3 M (coneE1 α β γ) * dot3 M (coneE2 α β γ)) =
            -c2 * (dot3 M (coneE2 α β γ)) ^ 2 - c3 * (dot3 M (coneE2 α β γ) * dot3 M (coneE3 α β γ)) := by
          linear_combination dot3 M (coneE2 α β γ) * hdec.symm
        have hsq : 0 ≤ (dot3 M (coneE2 α β γ)) ^ 2 := sq_nonneg _
        nlinarith

private lemma orientPos_neg_left {u v : Vec3} (h : dot3 u v ≠ 0) :
    orientPos (smul3 (-1) u) v = orientPos u v := by
  unfold orientPos
  rw [dot3_smul3_left]
  by_cases hp : 0 < dot3 u v
  · have hn : ¬ (0 < -1 * dot3 u v) := by linarith
    simp only [hp, hn, ↓reduceIte]; ext <;> dsimp [smul3] <;> ring
  · have hlt : dot3 u v < 0 := lt_of_le_of_ne (le_of_not_gt hp) h
    have hp' : 0 < -1 * dot3 u v := by linarith
    simp only [hp, hp', ↓reduceIte]

lemma base_opp_of_side13_nonneg {α β γ M x : Vec3} (hdet : dot3 γ (cross3 α β) ≠ 0)
    (hx : InConeSharp α β γ x) (hMx : dot3 M x = 0)
    (hside13 : 0 ≤ dot3 M (coneE1 α β γ) * dot3 M (coneE3 α β γ)) :
    dot3 M (coneE1 α β γ) * dot3 M (coneE2 α β γ) ≤ 0 := by
  have hdet' : dot3 γ (cross3 β α) ≠ 0 := by
    intro h0; apply hdet
    have : dot3 γ (cross3 α β) = -dot3 γ (cross3 β α) := by dsimp [dot3, cross3]; ring
    linarith
  have he12 : coneE1 β α γ = coneE2 α β γ := by
    unfold coneE1 coneE2
    have hc : cross3 α γ = smul3 (-1) (cross3 γ α) := by ext <;> dsimp [cross3, smul3] <;> ring
    have h2 : dot3 (cross3 γ α) β ≠ 0 := by
      have : dot3 (cross3 γ α) β = dot3 γ (cross3 α β) := by dsimp [dot3, cross3]; ring
      rwa [this]
    rw [hc, orientPos_neg_left h2]
  have he21 : coneE2 β α γ = coneE1 α β γ := by
    unfold coneE1 coneE2
    have hc : cross3 γ β = smul3 (-1) (cross3 β γ) := by ext <;> dsimp [cross3, smul3] <;> ring
    have h1 : dot3 (cross3 β γ) α ≠ 0 := by
      have : dot3 (cross3 β γ) α = dot3 γ (cross3 α β) := by dsimp [dot3, cross3]; ring
      rwa [this]
    rw [hc, orientPos_neg_left h1]
  have he33 : coneE3 β α γ = coneE3 α β γ := by
    unfold coneE3
    have hc : cross3 β α = smul3 (-1) (cross3 α β) := by ext <;> dsimp [cross3, smul3] <;> ring
    have h3 : dot3 (cross3 α β) γ ≠ 0 := by rw [dot3_comm]; exact hdet
    rw [hc, orientPos_neg_left h3]
  have hx' : InConeSharp β α γ x := by
    rcases hx with ⟨h1, h2, h3, h4⟩
    exact ⟨h2, h1, by linarith, h4⟩
  have h := base_opp_of_side23_nonneg hdet' hx' hMx (by rw [he21, he33]; exact hside13)
  rw [he12, he21] at h
  linarith

lemma orientPos_of_smul3_pos {v γ w : Vec3} {c : ℝ} (hc : c ≠ 0)
    (hw : w = smul3 c v) (hpos : 0 < dot3 γ w) :
    orientPos v γ = smul3 (1 / |c|) w := by
  have hpos' : 0 < c * dot3 v γ := by
    rw [hw, dot3_smul3_right, dot3_comm] at hpos
    exact hpos
  unfold orientPos
  rw [hw, smul3_smul3]
  by_cases hcp : 0 < c
  · have hvp : 0 < dot3 v γ := by nlinarith
    simp only [hvp, ↓reduceIte, abs_of_pos hcp, one_div_mul_cancel hc]
    ext <;> simp [smul3]
  · have hcn : c < 0 := lt_of_le_of_ne (le_of_not_gt hcp) hc
    have hvn : ¬ (0 < dot3 v γ) := by nlinarith
    simp only [hvn, ↓reduceIte, abs_of_neg hcn]
    have hc2 : 1 / (-c) * c = -1 := by rw [one_div, inv_mul_eq_iff_eq_mul₀ (neg_ne_zero.mpr hc)]; ring
    rw [hc2]

noncomputable def conePairs (s : Finset ℝ²) (α β γ : Vec3) : Finset (ℝ² × ℝ²) := by
  classical
  exact (s ×ˢ s).filter fun q =>
    q.1 ≠ q.2 ∧
    dot3 γ (cross3 (lift3 q.1) (lift3 q.2)) ≠ 0 ∧
    InConeSharp α β γ (orientPos (cross3 (lift3 q.1) (lift3 q.2)) γ)

theorem conePairs_nonempty_of_open_base {s : Finset ℝ²} {p a b : ℝ²} {sa sb sp : Bool}
    (has : a ∈ s) (hbs : b ∈ s)
    (hdet : dot3 (smul3 (sgnR sp) (lift3 p))
      (cross3 (smul3 (sgnR sa) (lift3 a)) (smul3 (sgnR sb) (lift3 b))) ≠ 0)
    {vz : Vec3} {z₁ z₂ : ℝ²}
    (hz₁s : z₁ ∈ s) (hz₂s : z₂ ∈ s) (hz₁p : z₁ ≠ p) (hz₂p : z₂ ≠ p) (hz12 : z₁ ≠ z₂)
    (hαz : 0 < dot3 (smul3 (sgnR sa) (lift3 a)) vz)
    (hβz : 0 < dot3 (smul3 (sgnR sb) (lift3 b)) vz)
    (hγz : dot3 (smul3 (sgnR sp) (lift3 p)) vz = 0)
    (hvz1 : dot3 (lift3 z₁) vz = 0)
    (hvz2 : dot3 (lift3 z₂) vz = 0) :
    (conePairs s (smul3 (sgnR sa) (lift3 a)) (smul3 (sgnR sb) (lift3 b))
      (smul3 (sgnR sp) (lift3 p))).Nonempty := by
  classical
  let α := smul3 (sgnR sa) (lift3 a)
  let β := smul3 (sgnR sb) (lift3 b)
  let γ := smul3 (sgnR sp) (lift3 p)
  let e1 := coneE1 α β γ
  let e2 := coneE2 α β γ
  let e3 := coneE3 α β γ
  have he1 := coneE1_props hdet
  have he2 := coneE2_props hdet
  have he3 := coneE3_props hdet
  have hvze3 : cross3 vz e3 ≠ ⟨0, 0, 0⟩ := by
    intro hcr
    have he3_ne : e3 ≠ ⟨0, 0, 0⟩ := fun h0 => by
      have : 0 < dot3 γ e3 := he3.2.2; rw [h0] at this; simp [dot3] at this
    have heq := eq_smul3_of_cross3_eq_zero hcr he3_ne
    have h0 : dot3 γ vz = (dot3 vz e3 / dot3 e3 e3) * dot3 γ e3 := by
      conv_lhs => rw [heq]
      rw [dot3_smul3_right]
    rw [hγz] at h0
    rcases mul_eq_zero.mp h0.symm with hdiv | hg0
    · rw [hdiv] at heq
      have hvz0 : vz = ⟨0, 0, 0⟩ := by rw [heq]; ext <;> simp [smul3]
      rw [hvz0] at hαz; simp [dot3] at hαz
    · linarith [he3.2.2]
  have hex_zi : ∃ z ∈ s, z ≠ p ∧ dot3 (lift3 z) vz = 0 ∧ dot3 (lift3 z) e3 ≠ 0 := by
    by_cases h1 : dot3 (lift3 z₁) e3 = 0
    · refine ⟨z₂, hz₂s, hz₂p, hvz2, fun h2 => hz12 ?_⟩
      exact eq_of_lift3_ortho_pair hvze3 hvz1 h1 hvz2 h2
    · exact ⟨z₁, hz₁s, hz₁p, hvz1, h1⟩
  obtain ⟨z, hzs, hzp, hvz, hze3⟩ := hex_zi
  have hvz_dec := dot3_decomp_cone hdet (lift3 z) vz
  rw [hvz, hγz, zero_div, zero_mul, add_zero] at hvz_dec
  have hc1_pos : 0 < dot3 α vz / dot3 α e1 := div_pos hαz he1.1
  have hc2_pos : 0 < dot3 β vz / dot3 β e2 := div_pos hβz he2.2.1
  have hze1_ne : dot3 (lift3 z) e1 ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_add] at hvz_dec
    have hze2_0 : dot3 (lift3 z) e2 = 0 := (mul_eq_zero.mp hvz_dec.symm).resolve_left (ne_of_gt hc2_pos)
    have hp_e1 : dot3 (lift3 p) e1 = 0 := by
      have := he1.2.2; rw [dot3_smul3_left] at this
      exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sp)
    have hp_e2 : dot3 (lift3 p) e2 = 0 := by
      have := he2.2.2; rw [dot3_smul3_left] at this
      exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sp)
    have he12_ne : cross3 e1 e2 ≠ ⟨0, 0, 0⟩ := by
      intro hcr
      have he2_ne : e2 ≠ ⟨0, 0, 0⟩ := fun h => by have : 0 < dot3 β e2 := he2.2.1; rw [h] at this; simp [dot3] at this
      have heq := eq_smul3_of_cross3_eq_zero hcr he2_ne
      have : dot3 α e1 = (dot3 e1 e2 / dot3 e2 e2) * dot3 α e2 := by
        conv_lhs => rw [heq]
        rw [dot3_smul3_right]
      rw [he2.1, mul_zero] at this; linarith [he1.1]
    exact hzp (eq_of_lift3_ortho_pair he12_ne h0 hze2_0 hp_e1 hp_e2)
  have hopp12 : dot3 (lift3 z) e1 * dot3 (lift3 z) e2 < 0 := by
    have hrel : (dot3 β vz / dot3 β e2) * (dot3 (lift3 z) e1 * dot3 (lift3 z) e2) =
        -(dot3 α vz / dot3 α e1) * (dot3 (lift3 z) e1) ^ 2 := by
      linear_combination dot3 (lift3 z) e1 * hvz_dec.symm
    have hsq : 0 < (dot3 (lift3 z) e1) ^ 2 := sq_pos_of_ne_zero hze1_ne
    nlinarith
  have hchoice : dot3 (lift3 z) e1 * dot3 (lift3 z) e3 < 0 ∨
      dot3 (lift3 z) e2 * dot3 (lift3 z) e3 < 0 := by
    rcases lt_trichotomy (dot3 (lift3 z) e3) 0 with h3n | h30 | h3p
    · rcases lt_trichotomy (dot3 (lift3 z) e1) 0 with h1n | h10 | h1p
      · right; have : 0 < dot3 (lift3 z) e2 := by nlinarith
        nlinarith
      · exact (hze1_ne h10).elim
      · left; nlinarith
    · exact (hze3 h30).elim
    · rcases lt_trichotomy (dot3 (lift3 z) e1) 0 with h1n | h10 | h1p
      · left; nlinarith
      · exact (hze1_ne h10).elim
      · right; have : dot3 (lift3 z) e2 < 0 := by nlinarith
        nlinarith
  rcases hchoice with h13 | h23
  · let w := linComb3 |dot3 (lift3 z) e3| e1 |dot3 (lift3 z) e1| e3
    have hzw : dot3 (lift3 z) w = 0 := by
      dsimp [w]; rw [dot3_linComb3_right]
      rcases lt_trichotomy (dot3 (lift3 z) e1) 0 with h1n | h10 | h1p
      · have h3p : 0 < dot3 (lift3 z) e3 := by nlinarith
        rw [abs_of_pos h3p, abs_of_neg h1n]; ring
      · exact (hze1_ne h10).elim
      · have h3n : dot3 (lift3 z) e3 < 0 := by nlinarith
        rw [abs_of_neg h3n, abs_of_pos h1p]; ring
    have hbw : dot3 (lift3 b) w = 0 := by
      have hb1 : dot3 (lift3 b) e1 = 0 := by
        have := he1.2.1; rw [dot3_smul3_left] at this
        exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sb)
      have hb3 : dot3 (lift3 b) e3 = 0 := by
        have := he3.2.1; rw [dot3_smul3_left] at this
        exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sb)
      dsimp [w]; rw [dot3_linComb3_right, hb1, hb3]; ring
    have hαw : 0 < dot3 α w := by
      dsimp [w]; rw [dot3_linComb3_right, he3.1, mul_zero, add_zero]
      exact mul_pos (abs_pos.mpr hze3) he1.1
    have hβw : dot3 β w = 0 := by
      dsimp [w]; rw [dot3_linComb3_right, he1.2.1, he3.2.1]; ring
    have hγw : 0 < dot3 γ w := by
      dsimp [w]; rw [dot3_linComb3_right, he1.2.2, mul_zero, zero_add]
      exact mul_pos (abs_pos.mpr hze1_ne) he3.2.2
    have hbz : b ≠ z := by
      intro hbz_eq; subst hbz_eq
      have hb1 : dot3 (lift3 b) e1 = 0 := by
        have := he1.2.1; rw [dot3_smul3_left] at this
        exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sb)
      exact hze1_ne hb1
    have hw_ne : w ≠ ⟨0, 0, 0⟩ := fun h0 => by rw [h0] at hγw; simp [dot3] at hγw
    obtain ⟨c, hc_ne, hw_eq⟩ := eq_smul3_cross3_of_ortho hbz hw_ne hbw hzw
    have hγ_cr_ne : dot3 γ (cross3 (lift3 b) (lift3 z)) ≠ 0 := by
      intro h0; rw [hw_eq, dot3_smul3_right, h0, mul_zero] at hγw; exact lt_irrefl 0 hγw
    have hor_eq : orientPos (cross3 (lift3 b) (lift3 z)) γ = smul3 (1 / |c|) w :=
      orientPos_of_smul3_pos hc_ne hw_eq hγw
    refine ⟨(b, z), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbs, hzs⟩, hbz, hγ_cr_ne, ?_⟩⟩
    rw [hor_eq]
    have hpos_inv : 0 < 1 / |c| := one_div_pos.mpr (abs_pos.mpr hc_ne)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [dot3_smul3_right]; exact mul_nonneg (le_of_lt hpos_inv) (le_of_lt hαw)
    · rw [dot3_smul3_right, hβw, mul_zero]
    · rw [dot3_smul3_right, dot3_smul3_right, hβw, mul_zero, add_zero]; exact mul_pos hpos_inv hαw
    · rw [dot3_smul3_right]; exact mul_pos hpos_inv hγw
  · let w := linComb3 |dot3 (lift3 z) e3| e2 |dot3 (lift3 z) e2| e3
    have hze2_ne : dot3 (lift3 z) e2 ≠ 0 := fun h0 => by rw [h0, zero_mul] at h23; exact lt_irrefl 0 h23
    have hzw : dot3 (lift3 z) w = 0 := by
      dsimp [w]; rw [dot3_linComb3_right]
      rcases lt_trichotomy (dot3 (lift3 z) e2) 0 with h2n | h20 | h2p
      · have h3p : 0 < dot3 (lift3 z) e3 := by nlinarith
        rw [abs_of_pos h3p, abs_of_neg h2n]; ring
      · exact (hze2_ne h20).elim
      · have h3n : dot3 (lift3 z) e3 < 0 := by nlinarith
        rw [abs_of_neg h3n, abs_of_pos h2p]; ring
    have haw : dot3 (lift3 a) w = 0 := by
      have ha2 : dot3 (lift3 a) e2 = 0 := by
        have := he2.1; rw [dot3_smul3_left] at this
        exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sa)
      have ha3 : dot3 (lift3 a) e3 = 0 := by
        have := he3.1; rw [dot3_smul3_left] at this
        exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sa)
      dsimp [w]; rw [dot3_linComb3_right, ha2, ha3]; ring
    have hαw : dot3 α w = 0 := by
      dsimp [w]; rw [dot3_linComb3_right, he2.1, he3.1]; ring
    have hβw : 0 < dot3 β w := by
      dsimp [w]; rw [dot3_linComb3_right, he3.2.1, mul_zero, add_zero]
      exact mul_pos (abs_pos.mpr hze3) he2.2.1
    have hγw : 0 < dot3 γ w := by
      dsimp [w]; rw [dot3_linComb3_right, he2.2.2, mul_zero, zero_add]
      exact mul_pos (abs_pos.mpr hze2_ne) he3.2.2
    have haz : a ≠ z := by
      intro haz_eq; subst haz_eq
      have ha2 : dot3 (lift3 a) e2 = 0 := by
        have := he2.1; rw [dot3_smul3_left] at this
        exact (mul_eq_zero.mp this).resolve_left (sgnR_ne_zero sa)
      exact hze2_ne ha2
    have hw_ne : w ≠ ⟨0, 0, 0⟩ := fun h0 => by rw [h0] at hγw; simp [dot3] at hγw
    obtain ⟨c, hc_ne, hw_eq⟩ := eq_smul3_cross3_of_ortho haz hw_ne haw hzw
    have hγ_cr_ne : dot3 γ (cross3 (lift3 a) (lift3 z)) ≠ 0 := by
      intro h0; rw [hw_eq, dot3_smul3_right, h0, mul_zero] at hγw; exact lt_irrefl 0 hγw
    have hor_eq : orientPos (cross3 (lift3 a) (lift3 z)) γ = smul3 (1 / |c|) w :=
      orientPos_of_smul3_pos hc_ne hw_eq hγw
    refine ⟨(a, z), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨has, hzs⟩, haz, hγ_cr_ne, ?_⟩⟩
    rw [hor_eq]
    have hpos_inv : 0 < 1 / |c| := one_div_pos.mpr (abs_pos.mpr hc_ne)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [dot3_smul3_right, hαw, mul_zero]
    · rw [dot3_smul3_right]; exact mul_nonneg (le_of_lt hpos_inv) (le_of_lt hβw)
    · rw [dot3_smul3_right, dot3_smul3_right, hαw, mul_zero, zero_add]; exact mul_pos hpos_inv hβw
    · rw [dot3_smul3_right]; exact mul_pos hpos_inv hγw

end Erdos210
