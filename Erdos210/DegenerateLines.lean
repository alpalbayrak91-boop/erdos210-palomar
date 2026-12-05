/-
Copyright 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos210.Defs

@[expose] public section

namespace Erdos210

open EuclideanGeometry

private lemma line_eq_of_two_mem {a b x y : ℝ²}
    (hx : x ∈ line[ℝ, a, b]) (hy : y ∈ line[ℝ, a, b]) (hxy : x ≠ y) :
    line[ℝ, x, y] = line[ℝ, a, b] :=
  affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hxy

private lemma mem_ordinaryLines_of_only_two {s : Finset ℝ²} {x y : ℝ²}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≠ y)
    (honly : ∀ z ∈ s, z ∈ line[ℝ, x, y] → z = x ∨ z = y) :
    line[ℝ, x, y] ∈ ordinaryLines s := by
  unfold ordinaryLines
  classical
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product]
  refine ⟨⟨(x, y), ⟨⟨hx, hy⟩, hxy⟩, rfl⟩, ?_⟩
  have hfilt : (s.filter fun z => z ∈ line[ℝ, x, y]) = {x, y} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun hz => honly z hz.1 hz.2
    · rintro (hzx | hzy)
      · rw [hzx]; exact ⟨hx, left_mem_affineSpan_pair ℝ x y⟩
      · rw [hzy]; exact ⟨hy, right_mem_affineSpan_pair ℝ x y⟩
  rw [hfilt, Finset.card_pair hxy]

/-- **Two-Line Pencil / Near-Pencil Bound (Felsner p. 74 Reduction):**
If `p ∈ s` (`3 ≤ s.card`) and every `z ∈ s \ {p}` lies on one of two distinct lines
`L₁ = line[ℝ, p, u]` or `L₂ = line[ℝ, p, v]` (`L₁ ≠ L₂`, both nonempty on `s \ {p}`),
then `3 * s.card ≤ 7 * (ordinaryLines s).card`. -/
theorem kelly_moser_of_two_lines_through_point {s : Finset ℝ²} {p u v : ℝ²}
    (hn : 3 ≤ s.card) (hps : p ∈ s) (_hpu : p ≠ u) (_hpv : p ≠ v)
    (hne_L : line[ℝ, p, u] ≠ line[ℝ, p, v])
    (hcov : ∀ z ∈ s, z ≠ p → z ∈ line[ℝ, p, u] ∨ z ∈ line[ℝ, p, v])
    [DecidablePred (fun z : ℝ² => z ∈ line[ℝ, p, u])]
    [DecidablePred (fun z : ℝ² => z ∈ line[ℝ, p, v])]
    (hA_ne : ((s.erase p).filter (fun z => z ∈ line[ℝ, p, u])).Nonempty)
    (hB_ne : ((s.erase p).filter (fun z => z ∈ line[ℝ, p, v])).Nonempty) :
    3 * s.card ≤ 7 * (ordinaryLines s).card := by
  classical
  let L₁ := line[ℝ, p, u]
  let L₂ := line[ℝ, p, v]
  let A := (s.erase p).filter (fun z => z ∈ L₁)
  let B := (s.erase p).filter (fun z => z ∈ L₂)
  have hA_pos : 1 ≤ A.card := by simpa [A] using Finset.card_pos.mpr hA_ne
  have hB_pos : 1 ≤ B.card := by simpa [B] using Finset.card_pos.mpr hB_ne
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    have hzp : z ≠ p := (Finset.mem_erase.mp (Finset.mem_filter.mp hzA).1).1
    have hz1 : z ∈ L₁ := (Finset.mem_filter.mp hzA).2
    have hz2 : z ∈ L₂ := (Finset.mem_filter.mp hzB).2
    have heq1 : line[ℝ, p, z] = L₁ := line_eq_of_two_mem (left_mem_affineSpan_pair ℝ p u) hz1 hzp.symm
    have heq2 : line[ℝ, p, z] = L₂ := line_eq_of_two_mem (left_mem_affineSpan_pair ℝ p v) hz2 hzp.symm
    exact hne_L (heq1.symm.trans heq2)
  have hunion : A ∪ B = s.erase p := by
    ext z
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
    · rintro ⟨hzp, hzs⟩
      rcases hcov z hzs hzp with h1 | h2
      · exact Or.inl ⟨⟨hzp, hzs⟩, h1⟩
      · exact Or.inr ⟨⟨hzp, hzs⟩, h2⟩
  have hcard_sum : A.card + B.card = s.card - 1 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hps]
  have hx_not_L2 : ∀ x ∈ A, x ∉ L₂ := fun x hx hx2 =>
    Finset.disjoint_left.mp hdisj hx (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hx).1, hx2⟩)
  have hy_not_L1 : ∀ y ∈ B, y ∉ L₁ := fun y hy hy1 =>
    Finset.disjoint_right.mp hdisj hy (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, hy1⟩)
  have hcross_ord : ∀ x ∈ A, ∀ y ∈ B, line[ℝ, x, y] ∈ ordinaryLines s ∧ p ∉ line[ℝ, x, y] := by
    intro x hx y hy
    have hxp : x ≠ p := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).1
    have hxs : x ∈ s := (Finset.mem_erase.mp (Finset.mem_filter.mp hx).1).2
    have hx1 : x ∈ L₁ := (Finset.mem_filter.mp hx).2
    have hys : y ∈ s := (Finset.mem_erase.mp (Finset.mem_filter.mp hy).1).2
    have hy2 : y ∈ L₂ := (Finset.mem_filter.mp hy).2
    have hxy : x ≠ y := fun h => hx_not_L2 x hx (h ▸ hy2)
    have hp_not : p ∉ line[ℝ, x, y] := by
      intro hp_mem
      have heq_xy : line[ℝ, p, x] = line[ℝ, x, y] := line_eq_of_two_mem hp_mem (left_mem_affineSpan_pair ℝ x y) hxp.symm
      have heq_L1 : line[ℝ, p, x] = L₁ := line_eq_of_two_mem (left_mem_affineSpan_pair ℝ p u) hx1 hxp.symm
      exact hy_not_L1 y hy (heq_L1 ▸ heq_xy ▸ right_mem_affineSpan_pair ℝ x y)
    refine ⟨mem_ordinaryLines_of_only_two hxs hys hxy fun z hzs hz_mem => ?_, hp_not⟩
    by_cases hzp : z = p
    · exact (hp_not (hzp ▸ hz_mem)).elim
    · rcases hcov z hzs hzp with hz1 | hz2
      · left
        by_contra hzx
        have heq_xy : line[ℝ, x, z] = line[ℝ, x, y] := line_eq_of_two_mem (left_mem_affineSpan_pair ℝ x y) hz_mem (Ne.symm hzx)
        have heq_L1 : line[ℝ, x, z] = L₁ := line_eq_of_two_mem hx1 hz1 (Ne.symm hzx)
        exact hy_not_L1 y hy (heq_L1 ▸ heq_xy ▸ right_mem_affineSpan_pair ℝ x y)
      · right
        by_contra hzy
        have heq_xy : line[ℝ, y, z] = line[ℝ, x, y] := line_eq_of_two_mem (right_mem_affineSpan_pair ℝ x y) hz_mem (Ne.symm hzy)
        have heq_L2 : line[ℝ, y, z] = L₂ := line_eq_of_two_mem hy2 hz2 (Ne.symm hzy)
        exact hx_not_L2 x hx (heq_L2 ▸ heq_xy ▸ left_mem_affineSpan_pair ℝ x y)
  let prodAB : Finset (ℝ² × ℝ²) := A ×ˢ B
  let crossImg := prodAB.image (fun q => line[ℝ, q.1, q.2])
  have hcross_sub : crossImg ⊆ ordinaryLines s := by
    intro L hL
    obtain ⟨⟨x, y⟩, hxy_mem, rfl⟩ := Finset.mem_image.mp hL
    rcases Finset.mem_product.mp hxy_mem with ⟨hx, hy⟩
    exact (hcross_ord x hx y hy).1
  have hcross_inj : Set.InjOn (fun q : ℝ² × ℝ² => line[ℝ, q.1, q.2]) (prodAB : Set (ℝ² × ℝ²)) := by
    rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
    rcases Finset.mem_product.mp (Finset.mem_coe.mp h1) with ⟨hx₁, hy₁⟩
    rcases Finset.mem_product.mp (Finset.mem_coe.mp h2) with ⟨hx₂, hy₂⟩
    dsimp at heq
    have hx_eq : x₁ = x₂ := by
      by_contra hne
      have hx2_in : x₂ ∈ line[ℝ, x₁, y₁] := heq ▸ left_mem_affineSpan_pair ℝ x₂ y₂
      have h1_L1 : line[ℝ, x₁, x₂] = L₁ := line_eq_of_two_mem (Finset.mem_filter.mp hx₁).2 (Finset.mem_filter.mp hx₂).2 hne
      have h1_xy : line[ℝ, x₁, x₂] = line[ℝ, x₁, y₁] := line_eq_of_two_mem (left_mem_affineSpan_pair ℝ x₁ y₁) hx2_in hne
      exact hy_not_L1 y₁ hy₁ (h1_L1 ▸ h1_xy ▸ right_mem_affineSpan_pair ℝ x₁ y₁)
    have hy_eq : y₁ = y₂ := by
      by_contra hne
      have hy2_in : y₂ ∈ line[ℝ, x₁, y₁] := heq ▸ right_mem_affineSpan_pair ℝ x₂ y₂
      have h2_L2 : line[ℝ, y₁, y₂] = L₂ := line_eq_of_two_mem (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2 hne
      have h2_xy : line[ℝ, y₁, y₂] = line[ℝ, x₁, y₁] := line_eq_of_two_mem (right_mem_affineSpan_pair ℝ x₁ y₁) hy2_in hne
      exact hx_not_L2 x₁ hx₁ (h2_L2 ▸ h2_xy ▸ left_mem_affineSpan_pair ℝ x₁ y₁)
    exact Prod.ext hx_eq hy_eq
  have hcross_card : crossImg.card = A.card * B.card := by
    rw [Finset.card_image_of_injOn hcross_inj, Finset.card_product]
  by_cases hA1 : A.card = 1
  · obtain ⟨x₀, hx₀_eq⟩ := Finset.card_eq_one.mp hA1
    have hx₀A : x₀ ∈ A := hx₀_eq ▸ Finset.mem_singleton_self x₀
    have hx₀p : x₀ ≠ p := (Finset.mem_erase.mp (Finset.mem_filter.mp hx₀A).1).1
    have hx₀s : x₀ ∈ s := (Finset.mem_erase.mp (Finset.mem_filter.mp hx₀A).1).2
    have hx₀1 : x₀ ∈ L₁ := (Finset.mem_filter.mp hx₀A).2
    have hL1_eq : line[ℝ, p, x₀] = L₁ := line_eq_of_two_mem (left_mem_affineSpan_pair ℝ p u) hx₀1 hx₀p.symm
    have hL1_ord : L₁ ∈ ordinaryLines s := by
      rw [← hL1_eq]
      refine mem_ordinaryLines_of_only_two hps hx₀s hx₀p.symm fun z hzs hz_mem => ?_
      by_cases hzp : z = p
      · exact Or.inl hzp
      · right
        have hzA : z ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzp, hzs⟩, hL1_eq ▸ hz_mem⟩
        rw [hx₀_eq] at hzA
        exact Finset.mem_singleton.mp hzA
    have hL1_not_cross : L₁ ∉ crossImg := by
      intro hmem
      obtain ⟨⟨x, y⟩, hxy_mem, heq⟩ := Finset.mem_image.mp hmem
      rcases Finset.mem_product.mp hxy_mem with ⟨hx, hy⟩
      exact (hcross_ord x hx y hy).2 (heq ▸ left_mem_affineSpan_pair ℝ p u)
    have hins_sub : insert L₁ crossImg ⊆ ordinaryLines s :=
      Finset.insert_subset_iff.mpr ⟨hL1_ord, hcross_sub⟩
    have hcard_ge : s.card - 1 ≤ (ordinaryLines s).card := by
      have := Finset.card_le_card hins_sub
      rw [Finset.card_insert_of_notMem hL1_not_cross, hcross_card, hA1, one_mul] at this
      omega
    omega
  · by_cases hB1 : B.card = 1
    · obtain ⟨y₀, hy₀_eq⟩ := Finset.card_eq_one.mp hB1
      have hy₀B : y₀ ∈ B := hy₀_eq ▸ Finset.mem_singleton_self y₀
      have hy₀p : y₀ ≠ p := (Finset.mem_erase.mp (Finset.mem_filter.mp hy₀B).1).1
      have hy₀s : y₀ ∈ s := (Finset.mem_erase.mp (Finset.mem_filter.mp hy₀B).1).2
      have hy₀2 : y₀ ∈ L₂ := (Finset.mem_filter.mp hy₀B).2
      have hL2_eq : line[ℝ, p, y₀] = L₂ := line_eq_of_two_mem (left_mem_affineSpan_pair ℝ p v) hy₀2 hy₀p.symm
      have hL2_ord : L₂ ∈ ordinaryLines s := by
        rw [← hL2_eq]
        refine mem_ordinaryLines_of_only_two hps hy₀s hy₀p.symm fun z hzs hz_mem => ?_
        by_cases hzp : z = p
        · exact Or.inl hzp
        · right
          have hzB : z ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzp, hzs⟩, hL2_eq ▸ hz_mem⟩
          rw [hy₀_eq] at hzB
          exact Finset.mem_singleton.mp hzB
      have hL2_not_cross : L₂ ∉ crossImg := by
        intro hmem
        obtain ⟨⟨x, y⟩, hxy_mem, heq⟩ := Finset.mem_image.mp hmem
        rcases Finset.mem_product.mp hxy_mem with ⟨hx, hy⟩
        exact (hcross_ord x hx y hy).2 (heq ▸ left_mem_affineSpan_pair ℝ p v)
      have hins_sub : insert L₂ crossImg ⊆ ordinaryLines s :=
        Finset.insert_subset_iff.mpr ⟨hL2_ord, hcross_sub⟩
      have hcard_ge : s.card - 1 ≤ (ordinaryLines s).card := by
        have := Finset.card_le_card hins_sub
        rw [Finset.card_insert_of_notMem hL2_not_cross, hcross_card, hB1, mul_one] at this
        omega
      omega
    · have hA2 : 2 ≤ A.card := by omega
      have hB2 : 2 ≤ B.card := by omega
      have hZ : 2 * ((A.card : ℤ) + (B.card : ℤ) - 2) ≤ (A.card : ℤ) * (B.card : ℤ) := by
        have haZ : (2 : ℤ) ≤ A.card := by exact_mod_cast hA2
        have hbZ : (2 : ℤ) ≤ B.card := by exact_mod_cast hB2
        nlinarith
      have hprod_ge : 2 * (A.card + B.card - 2) ≤ A.card * B.card := by
        have hsum2 : 2 ≤ A.card + B.card := by omega
        zify [hsum2] at hZ ⊢
        exact hZ
      have hord_ge : A.card * B.card ≤ (ordinaryLines s).card := by
        rw [← hcross_card]; exact Finset.card_le_card hcross_sub
      omega


end Erdos210
