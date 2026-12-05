/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos210.Defs
public import Erdos210.KellyMoserCore
public import Erdos210.DegenerateLines

@[expose] public section

namespace Erdos210

open EuclideanGeometry
open scoped BigOperators

lemma orientPos_swap_cross {u a b : Vec3} (h : dot3 u (cross3 a b) ≠ 0) :
    orientPos u (cross3 b a) = smul3 (-1) (orientPos u (cross3 a b)) := by
  have hswap : dot3 u (cross3 b a) = -dot3 u (cross3 a b) := by dsimp [dot3, cross3]; ring
  unfold orientPos
  rw [hswap]
  by_cases hp : 0 < dot3 u (cross3 a b)
  · have hn : ¬ (0 < -dot3 u (cross3 a b)) := by linarith
    simp [hp, hn]
  · have hlt : dot3 u (cross3 a b) < 0 := lt_of_le_of_ne (le_of_not_gt hp) h
    have hpos' : 0 < -dot3 u (cross3 a b) := by linarith
    simp only [hp, hpos', ↓reduceIte]
    ext <;> dsimp [smul3] <;> ring

/-! ### 2. Swap Symmetry `(p, q) ↔ (q, p)` and Line-Level Attachment Bound (`≤ 4`) -/

/-- Swapping `(p, q)` with `(q, p)` maps quadrant `(sp, sq)` to `(!sq, !sp)`. -/
theorem isQuadrantAttached_swap {s : Finset ℝ²} {p q r : ℝ²} {sp sq : Bool}
    (hord : ∀ t ∈ s, t ≠ p → t ≠ q → dot3 (lift3 t) (cross3 (lift3 p) (lift3 q)) ≠ 0)
    (h : IsQuadrantAttached s p q r sp sq) :
    IsQuadrantAttached s q p r (!sq) (!sp) := by
  rcases h with ⟨hrs, hrp, hrq, hatt⟩
  refine ⟨hrs, hrq, hrp, fun t hts htq htp => ?_⟩
  have htr_ord := hord r hrs hrp hrq
  have htt_ord := hord t hts htp htq
  have hor_r := orientPos_swap_cross (u := lift3 r) (a := lift3 p) (b := lift3 q) htr_ord
  have hor_t := orientPos_swap_cross (u := lift3 t) (a := lift3 p) (b := lift3 q) htt_ord
  obtain ⟨hP, hQ⟩ := hatt t hts htp htq
  have hbeq : ((!sq) == (!sp)) = (sp == sq) := by cases sp <;> cases sq <;> rfl
  have hsgn_not : ∀ b : Bool, sgnR (!b) = -sgnR b := fun b => by cases b <;> simp [sgnR]
  constructor
  · have heq : dot3 (orientPos (lift3 t) (cross3 (lift3 q) (lift3 p)))
        (coneRayP q p r (!sq) (!sp)) =
        dot3 (orientPos (lift3 t) (cross3 (lift3 p) (lift3 q)))
        (coneRayQ p q r sp sq) := by
      dsimp [coneRayP, coneRayQ]
      rw [hor_r, hor_t, hbeq, hsgn_not sp]
      dsimp [dot3, cross3, smul3]
      ring
    linarith
  · have heq : dot3 (orientPos (lift3 t) (cross3 (lift3 q) (lift3 p)))
        (coneRayQ q p r (!sq) (!sp)) =
        dot3 (orientPos (lift3 t) (cross3 (lift3 p) (lift3 q)))
        (coneRayP p q r sp sq) := by
      dsimp [coneRayP, coneRayQ]
      rw [hor_r, hor_t, hbeq, hsgn_not sq]
      dsimp [dot3, cross3, smul3]
      ring
    linarith

/-- Endpoint-order-independent attachment relation `Att r L` on affine lines `L`. -/
def IsLineAttached (s : Finset ℝ²) (r : ℝ²) (L : AffineSubspace ℝ ℝ²) : Prop :=
  ∃ p ∈ s, ∃ q ∈ s, p ≠ q ∧ L = line[ℝ, p, q] ∧
    ∃ sp sq : Bool, IsQuadrantAttached s p q r sp sq

/-- **Line-Level Four-Attachment Theorem (Discharging `hcol_att` of `kelly_moser_double_count`):**
Every ordinary line `L ∈ ordinaryLines s` is attached to at most `4` points of `s`. -/
theorem line_attached_le_four (s : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (hL : L ∈ ordinaryLines s)
    [DecidablePred (fun r : ℝ² => IsLineAttached s r L)] :
    (s.filter (fun r => IsLineAttached s r L)).card ≤ 4 := by
  classical
  have hL' : L ∈ (((s ×ˢ s).filter fun p => p.1 ≠ p.2).image fun p => line[ℝ, p.1, p.2]).filter
      fun L => (s.filter fun p => p ∈ L).card = 2 := by
    simpa [ordinaryLines] using hL
  rcases Finset.mem_filter.mp hL' with ⟨himg, hcard2⟩
  obtain ⟨⟨p₀, q₀⟩, hpq_mem, rfl⟩ := Finset.mem_image.mp himg
  rcases Finset.mem_filter.mp hpq_mem with ⟨hpq_prod, hp₀q₀⟩
  rcases Finset.mem_product.mp hpq_prod with ⟨hp₀s, hq₀s⟩
  dsimp at hp₀q₀ hcard2 ⊢
  have hsub_pair : ({p₀, q₀} : Finset ℝ²) ⊆ s.filter (fun x => x ∈ line[ℝ, p₀, q₀]) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hxp | hxq
    · rw [hxp]; exact Finset.mem_filter.mpr ⟨hp₀s, left_mem_affineSpan_pair ℝ p₀ q₀⟩
    · rw [Finset.mem_singleton.mp hxq]
      exact Finset.mem_filter.mpr ⟨hq₀s, right_mem_affineSpan_pair ℝ p₀ q₀⟩
  have hfilt_eq : s.filter (fun x => x ∈ line[ℝ, p₀, q₀]) = {p₀, q₀} :=
    (Finset.eq_of_subset_of_card_le hsub_pair (by rw [hcard2, Finset.card_pair hp₀q₀])).symm
  have hord₀ : ∀ t ∈ s, t ≠ p₀ → t ≠ q₀ →
      dot3 (lift3 t) (cross3 (lift3 p₀) (lift3 q₀)) ≠ 0 := by
    intro t hts htp htq h0
    have ht_mem : t ∈ line[ℝ, p₀, q₀] := (mem_line_iff_dot3_cross3_eq_zero hp₀q₀).mpr h0
    have ht_in : t ∈ ({p₀, q₀} : Finset ℝ²) := hfilt_eq ▸ Finset.mem_filter.mpr ⟨hts, ht_mem⟩
    rcases Finset.mem_insert.mp ht_in with rfl | htq'
    · exact htp rfl
    · exact htq (Finset.mem_singleton.mp htq')
  have hred : ∀ r ∈ s, IsLineAttached s r line[ℝ, p₀, q₀] →
      ∃ sp sq : Bool, IsQuadrantAttached s p₀ q₀ r sp sq := by
    rintro r _ ⟨p, hps, q, hqs, hpq, hLeq, sp, sq, hatt⟩
    have hp_in : p ∈ ({p₀, q₀} : Finset ℝ²) := by
      rw [← hfilt_eq]; exact Finset.mem_filter.mpr ⟨hps, hLeq ▸ left_mem_affineSpan_pair ℝ p q⟩
    have hq_in : q ∈ ({p₀, q₀} : Finset ℝ²) := by
      rw [← hfilt_eq]; exact Finset.mem_filter.mpr ⟨hqs, hLeq ▸ right_mem_affineSpan_pair ℝ p q⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp_in hq_in
    have hord_qp : ∀ t ∈ s, t ≠ q₀ → t ≠ p₀ →
        dot3 (lift3 t) (cross3 (lift3 q₀) (lift3 p₀)) ≠ 0 := by
      intro t hts htq htp h0
      apply hord₀ t hts htp htq
      have : dot3 (lift3 t) (cross3 (lift3 q₀) (lift3 p₀)) =
          -dot3 (lift3 t) (cross3 (lift3 p₀) (lift3 q₀)) := by dsimp [dot3, cross3]; ring
      linarith
    rcases hp_in with hp1 | hp2 <;> rcases hq_in with hq1 | hq2
    · exact (hpq (hp1.trans hq1.symm)).elim
    · rw [hp1, hq2] at hatt; exact ⟨sp, sq, hatt⟩
    · rw [hp2, hq1] at hatt; exact ⟨!sq, !sp, isQuadrantAttached_swap hord_qp hatt⟩
    · exact (hpq (hp2.trans hq2.symm)).elim
  let quads : Finset (Bool × Bool) := Finset.univ
  have hcov : s.filter (fun r => IsLineAttached s r line[ℝ, p₀, q₀]) ⊆
      quads.biUnion (fun qd => s.filter (fun r => IsQuadrantAttached s p₀ q₀ r qd.1 qd.2)) := by
    intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hrs, hLa⟩
    obtain ⟨sp, sq, hatt⟩ := hred r hrs hLa
    exact Finset.mem_biUnion.mpr ⟨(sp, sq), Finset.mem_univ _, Finset.mem_filter.mpr ⟨hrs, hatt⟩⟩
  calc (s.filter (fun r => IsLineAttached s r line[ℝ, p₀, q₀])).card
      ≤ (quads.biUnion (fun qd => s.filter (fun r => IsQuadrantAttached s p₀ q₀ r qd.1 qd.2))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ qd ∈ quads, (s.filter (fun r => IsQuadrantAttached s p₀ q₀ r qd.1 qd.2)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _qd ∈ quads, 1 := by
        refine Finset.sum_le_sum fun qd _ => ?_
        rw [Finset.card_le_one_iff]
        intro r₁ r₂ hr₁ hr₂
        simp only [Finset.mem_filter] at hr₁ hr₂
        exact unique_quadrant_attached qd.1 qd.2 hord₀ hr₁.2 hr₂.2
    _ = 4 := by simp [quads]

/-! ### 3. Pencil Dichotomy (`= 2` Degenerate Pencil vs. `≥ 3` Pencils Around Every `p ∈ s`) -/

/-- Connecting lines from `p` to `s \ {p}`. -/
noncomputable def pencilLines (s : Finset ℝ²) (p : ℝ²) : Finset (AffineSubspace ℝ ℝ²) := by
  classical
  exact (s.erase p).image (fun q => line[ℝ, p, q])

/-- Every point `p ∈ s` of a noncollinear set `s` (`3 ≤ s.card`) sends at least `2` distinct
connecting lines to `s \ {p}`. -/
theorem two_le_card_pencilLines {s : Finset ℝ²} {p : ℝ²}
    (hn : 3 ≤ s.card) (hncol : ¬ Collinear ℝ (s : Set ℝ²)) (hps : p ∈ s) :
    2 ≤ (pencilLines s p).card := by
  classical
  have herase_card : 2 ≤ (s.erase p).card := by
    rw [Finset.card_erase_of_mem hps]; omega
  obtain ⟨u, hu_mem⟩ := Finset.card_pos.mp (by omega : 0 < (s.erase p).card)
  have hup : u ≠ p := (Finset.mem_erase.mp hu_mem).1
  have hL_in : line[ℝ, p, u] ∈ pencilLines s p := by
    unfold pencilLines; exact Finset.mem_image.mpr ⟨u, hu_mem, rfl⟩
  by_contra hlt
  have hle1 : (pencilLines s p).card ≤ 1 := by omega
  have heq_sing : pencilLines s p = {line[ℝ, p, u]} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hL_in, fun L hL => ?_⟩
    exact Finset.card_le_one_iff.mp hle1 hL hL_in
  apply hncol
  refine collinear_iff_of_mem (Finset.mem_coe.mpr hps) |>.mpr ⟨u -ᵥ p, fun z hzs => ?_⟩
  by_cases hzp : z = p
  · exact ⟨0, by simp [hzp]⟩
  · have hz_er : z ∈ s.erase p := Finset.mem_erase.mpr ⟨hzp, hzs⟩
    have hzL : line[ℝ, p, z] ∈ pencilLines s p := by
      unfold pencilLines; exact Finset.mem_image.mpr ⟨z, hz_er, rfl⟩
    rw [heq_sing, Finset.mem_singleton] at hzL
    have hz_in : z ∈ line[ℝ, p, u] := hzL ▸ right_mem_affineSpan_pair ℝ p z
    obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz_in
    refine ⟨t, ?_⟩
    simpa [AffineMap.lineMap_apply] using ht.symm

/-- **Pencil Dichotomy Theorem:** For any noncollinear `s : Finset ℝ²` (`3 ≤ s.card`), either
some `p ∈ s` is covered by two distinct lines `line[ℝ, p, u] ≠ line[ℝ, p, v]` with `u, v ∈ s \ {p}`
(the exact input to `Erdos210DegenerateLines.kelly_moser_of_two_lines_through_point`), or every
`p ∈ s` has `3 ≤ (pencilLines s p).card`. -/
theorem pencil_dichotomy {s : Finset ℝ²}
    (hn : 3 ≤ s.card) (hncol : ¬ Collinear ℝ (s : Set ℝ²)) :
    (∃ p ∈ s, ∃ u ∈ s.erase p, ∃ v ∈ s.erase p,
      line[ℝ, p, u] ≠ line[ℝ, p, v] ∧
      ∀ z ∈ s, z ≠ p → z ∈ line[ℝ, p, u] ∨ z ∈ line[ℝ, p, v]) ∨
    (∀ p ∈ s, 3 ≤ (pencilLines s p).card) := by
  classical
  by_cases h3 : ∀ p ∈ s, 3 ≤ (pencilLines s p).card
  · exact Or.inr h3
  · left
    push Not at h3
    obtain ⟨p, hps, hlt3⟩ := h3
    have hge2 := two_le_card_pencilLines hn hncol hps
    have heq2 : (pencilLines s p).card = 2 := by omega
    obtain ⟨L₁, L₂, hL12, hpencil_eq⟩ := Finset.card_eq_two.mp heq2
    have hL1_mem : L₁ ∈ pencilLines s p := hpencil_eq ▸ Finset.mem_insert_self L₁ {L₂}
    have hL2_mem : L₂ ∈ pencilLines s p :=
      hpencil_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self L₂)
    unfold pencilLines at hL1_mem hL2_mem
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hL1_mem
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hL2_mem
    refine ⟨p, hps, u, hu, v, hv, hL12, fun z hzs hzp => ?_⟩
    have hz_in : line[ℝ, p, z] ∈ pencilLines s p := by
      unfold pencilLines; exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzp, hzs⟩, rfl⟩
    rw [hpencil_eq, Finset.mem_insert, Finset.mem_singleton] at hz_in
    rcases hz_in with h1 | h2
    · exact Or.inl (h1 ▸ right_mem_affineSpan_pair ℝ p z)
    · exact Or.inr (h2 ▸ right_mem_affineSpan_pair ℝ p z)

/-! ### 4. Finite Barycentric Minimum Principle (Closing Felsner Lemma 5.6) -/

/-- **Finite Barycentric Minimum Principle:**
In any nonempty finite set `X : Finset Vec3` of points inside `{α > 0, β > 0, γ > 0}`, there exists
`x* ∈ X` minimizing `baryHeight α β γ`, and no plane `M` passing through `x*` and an open-segment
point `v₂ = (1 - t) • v₁ + t • v₃` (`0 < t < 1`, `dot3 M v₁ ≠ 0`) can have its edge intersections
in `X`. -/
theorem exists_min_baryHeight_no_base_crossing (α β γ : Vec3) (X : Finset Vec3)
    (hX_ne : X.Nonempty)
    (hX_pos : ∀ x ∈ X, 0 < dot3 α x ∧ 0 < dot3 β x ∧ 0 < dot3 γ x) :
    ∃ xstar ∈ X,
      (∀ y ∈ X, baryHeight α β γ xstar ≤ baryHeight α β γ y) ∧
      ∀ (M v₁ v₂ v₃ : Vec3) (t : ℝ),
        0 ≤ dot3 α v₁ → 0 ≤ dot3 β v₁ → dot3 γ v₁ = 0 → 0 < dot3 α v₁ + dot3 β v₁ →
        0 ≤ dot3 α v₃ → 0 ≤ dot3 β v₃ → dot3 γ v₃ = 0 → 0 < dot3 α v₃ + dot3 β v₃ →
        0 < t → t < 1 → v₂ = linComb3 (1 - t) v₁ t v₃ →
        dot3 M v₂ = 0 → dot3 M v₁ ≠ 0 → dot3 M xstar ≠ 0 →
        ¬ (∃ x' ∈ X, dot3 M x' = 0 ∧
            ((∃ a b : ℝ, 0 < a ∧ 0 < b ∧ x' = linComb3 a v₁ b xstar) ∨
             (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ x' = linComb3 a v₃ b xstar))) := by
  obtain ⟨xstar, hx_mem, hmin⟩ := Finset.exists_min_image X (baryHeight α β γ) hX_ne
  rcases hX_pos xstar hx_mem with ⟨hαx, hβx, hγx⟩
  refine ⟨xstar, hx_mem, hmin, ?_⟩
  rintro M v₁ v₂ v₃ t hα1 hβ1 hγ1 hab1 hα3 hβ3 hγ3 hab3 ht0 ht1 hv₂ hMv₂ hMv₁ hMx
    ⟨x', hx'_mem, _hMx', hcomb⟩
  have hlt : baryHeight α β γ x' < baryHeight α β γ xstar := by
    have hstep : ∀ (vk : Vec3) (a b : ℝ),
        0 ≤ dot3 α vk → 0 ≤ dot3 β vk → dot3 γ vk = 0 → 0 < dot3 α vk + dot3 β vk →
        0 < a → 0 < b → x' = linComb3 a vk b xstar →
        baryHeight α β γ x' < baryHeight α β γ xstar := by
      intro vk a b hαk hβk hγk habk ha hb hxeq
      have hα_lin : dot3 α x' = a * dot3 α vk + b * dot3 α xstar := by
        rw [hxeq]; dsimp [dot3, linComb3]; ring
      have hβ_lin : dot3 β x' = a * dot3 β vk + b * dot3 β xstar := by
        rw [hxeq]; dsimp [dot3, linComb3]; ring
      have hγ_lin : dot3 γ x' = b * dot3 γ xstar := by
        have : dot3 γ x' = a * dot3 γ vk + b * dot3 γ xstar := by
          rw [hxeq]; dsimp [dot3, linComb3]; ring
        rw [this, hγk]; ring
      unfold baryHeight
      have hden_x : 0 < dot3 α xstar + dot3 β xstar + dot3 γ xstar := by linarith
      have hden_x' : 0 < dot3 α x' + dot3 β x' + dot3 γ x' := by
        rw [hα_lin, hβ_lin, hγ_lin]; nlinarith
      rw [div_lt_div_iff₀ hden_x' hden_x, hγ_lin, hα_lin, hβ_lin]
      have hpos3 : 0 < dot3 γ xstar * (a * (dot3 α vk + dot3 β vk)) :=
        mul_pos hγx (mul_pos ha habk)
      linarith
    rcases hcomb with ⟨a, b, ha, hb, hxeq⟩ | ⟨a, b, ha, hb, hxeq⟩
    · exact hstep v₁ a b hα1 hβ1 hγ1 hab1 ha hb hxeq
    · exact hstep v₃ a b hα3 hβ3 hγ3 hab3 ha hb hxeq
  exact not_lt_of_ge (hmin x' hx'_mem) hlt

/-! ### 5. Near-Pencil Construction & Proof of `∀ n ≥ 3, f n ≤ n` -/

noncomputable def pt2 (x y : ℝ) : ℝ² := !₂[x, y]

@[simp] lemma pt2_zero (x y : ℝ) : pt2 x y 0 = x := rfl
@[simp] lemma pt2_one (x y : ℝ) : pt2 x y 1 = y := rfl

private lemma pt2_axis_injective : Function.Injective (fun k : ℕ => pt2 (k : ℝ) 0) := by
  intro a b h
  have h0 : (a : ℝ) = (b : ℝ) := congrArg (fun v : ℝ² => v 0) h
  exact Nat.cast_injective h0

private lemma apex_not_mem_axis (m : ℕ) :
    pt2 0 1 ∉ (Finset.range m).image (fun k : ℕ => pt2 (k : ℝ) 0) := by
  intro hmem
  obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
  have h1 := congrArg (fun v : ℝ² => v 1) hk
  simp at h1

private lemma nearPencil_not_collinear {n : ℕ} (hn : 3 ≤ n) :
    ¬ Collinear ℝ ((insert (pt2 0 1) ((Finset.range (n - 1)).image (fun k : ℕ => pt2 (k : ℝ) 0)) : Finset ℝ²) : Set ℝ²) := by
  let S : Finset ℝ² := insert (pt2 0 1) ((Finset.range (n - 1)).image (fun k : ℕ => pt2 (k : ℝ) 0))
  have hp0 : pt2 0 0 ∈ S := by
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), ?_⟩)
    simp
  have hp1 : pt2 1 0 ∈ S := by
    refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), ?_⟩)
    simp
  have hq : pt2 0 1 ∈ S := Finset.mem_insert_self _ _
  intro hcol
  rw [collinear_iff_of_mem (Finset.mem_coe.mpr hp0)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨t1, ht1⟩ := hv (pt2 1 0) (Finset.mem_coe.mpr hp1)
  obtain ⟨tq, htq⟩ := hv (pt2 0 1) (Finset.mem_coe.mpr hq)
  have ht1_0 : t1 * v 0 = 1 := by simpa using congrArg (fun w : ℝ² => w 0) ht1.symm
  have ht1_1 : t1 * v 1 = 0 := by simpa using congrArg (fun w : ℝ² => w 1) ht1
  have htq_0 : tq * v 0 = 0 := by simpa using congrArg (fun w : ℝ² => w 0) htq
  have htq_1 : tq * v 1 = 1 := by simpa using congrArg (fun w : ℝ² => w 1) htq.symm
  have ht1_ne : t1 ≠ 0 := fun h => by rw [h, zero_mul] at ht1_0; norm_num at ht1_0
  have hv1 : v 1 = 0 := (mul_eq_zero.mp ht1_1).resolve_left ht1_ne
  rw [hv1, mul_zero] at htq_1
  norm_num at htq_1

/-- **Near-Pencil Upper Bound (Discharging `hUpper` of `all_four_erdos_210_of_kelly_moser`):**
For every `n ≥ 3`, `f n ≤ n`. -/
theorem near_pencil_upper_bound (n : ℕ) (hn : 3 ≤ n) : f n ≤ n := by
  classical
  let axis : Finset ℝ² := (Finset.range (n - 1)).image (fun k : ℕ => pt2 (k : ℝ) 0)
  let q₀ : ℝ² := pt2 0 1
  let S : Finset ℝ² := insert q₀ axis
  have haxis_card : axis.card = n - 1 := by
    rw [Finset.card_image_of_injective _ pt2_axis_injective, Finset.card_range]
  have hS_card : S.card = n := by
    rw [Finset.card_insert_of_notMem (apex_not_mem_axis (n - 1)), haxis_card]; omega
  have hncol : ¬ Collinear ℝ (S : Set ℝ²) := nearPencil_not_collinear hn
  have hord_le : (ordinaryLines S).card ≤ n := by
    let Laxis : AffineSubspace ℝ ℝ² := line[ℝ, pt2 0 0, pt2 1 0]
    have hmem_Laxis : ∀ x ∈ axis, x ∈ Laxis := by
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(k : ℝ), ?_⟩
      ext i; fin_cases i <;> simp [AffineMap.lineMap_apply]
    have hsub : ordinaryLines S ⊆ insert Laxis (axis.image (fun x => line[ℝ, q₀, x])) := by
      intro L hL
      have hL' : L ∈ (((S ×ˢ S).filter fun p => p.1 ≠ p.2).image fun p => line[ℝ, p.1, p.2]).filter
          fun L => (S.filter fun p => p ∈ L).card = 2 := by
        simpa [ordinaryLines] using hL
      rcases Finset.mem_filter.mp hL' with ⟨himg, _⟩
      obtain ⟨⟨a, b⟩, hab_mem, rfl⟩ := Finset.mem_image.mp himg
      rcases Finset.mem_filter.mp hab_mem with ⟨hab_prod, hab_ne⟩
      rcases Finset.mem_product.mp hab_prod with ⟨haS, hbS⟩
      dsimp at hab_ne ⊢
      rcases Finset.mem_insert.mp haS with rfl | ha_ax
      · rcases Finset.mem_insert.mp hbS with rfl | hb_ax
        · exact (hab_ne rfl).elim
        · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨b, hb_ax, rfl⟩)
      · rcases Finset.mem_insert.mp hbS with rfl | hb_ax
        · have hcomm : line[ℝ, a, q₀] = line[ℝ, q₀, a] := by simp [Set.pair_comm]
          rw [hcomm]
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, ha_ax, rfl⟩)
        · have heq : line[ℝ, a, b] = Laxis :=
            affineSpan_pair_eq_of_mem_of_mem_of_ne (hmem_Laxis a ha_ax) (hmem_Laxis b hb_ax) hab_ne
          exact heq ▸ Finset.mem_insert_self _ _
    calc (ordinaryLines S).card
        ≤ (insert Laxis (axis.image (fun x => line[ℝ, q₀, x]))).card := Finset.card_le_card hsub
      _ ≤ (axis.image (fun x => line[ℝ, q₀, x])).card + 1 := Finset.card_insert_le _ _
      _ ≤ axis.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
      _ = n := by rw [haxis_card]; omega
  have hmem_f : (ordinaryLines S).card ∈ {m : ℕ | ∃ s : Finset ℝ²,
      s.card = n ∧ ¬ Collinear ℝ (s : Set ℝ²) ∧ (ordinaryLines s).card = m} :=
    ⟨S, hS_card, hncol, rfl⟩
  exact (Nat.sInf_le hmem_f).trans hord_le


end Erdos210
