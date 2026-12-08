/-
Copyright 2026 Alp Albayrak.
Erdos Problem 210 (Ordinary Lines) — Palomar M1-M5 Pure-Init Core & Skeleton.
Zero Mathlib imports (Pure-Init Lean 4.36.0 / 4.37.0-rc1 compatible).
-/

namespace Erdos210PalomarM1M5

-- ============================================================================
-- M1: Pure-Init 2D Integer Geometry, Collinearity & Ordinary Line Core
-- ============================================================================

abbrev Pt2 := Int × Int

def det2 (a b c : Pt2) : Int :=
  (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

def collinear3 (a b c : Pt2) : Bool :=
  det2 a b c == 0

theorem det2_self_left (a c : Pt2) : det2 a a c = 0 := by
  simp [det2]

theorem det2_self_right (a b : Pt2) : det2 a b b = 0 := by
  unfold det2
  have h : (b.1 - a.1) * (b.2 - a.2) = (b.2 - a.2) * (b.1 - a.1) := Int.mul_comm _ _
  omega

theorem det2_self_outer (a b : Pt2) : det2 a b a = 0 := by
  simp [det2]

theorem collinear3_refl_left (a c : Pt2) : collinear3 a a c = true := by
  simp [collinear3, det2_self_left]

theorem collinear3_refl_right (a b : Pt2) : collinear3 a b b = true := by
  simp [collinear3, det2_self_right]

/-- Check whether all points in a list are pairwise distinct. -/
def allDistinct : List Pt2 → Bool
  | [] => true
  | p :: ps => !(ps.any (fun q => p == q)) && allDistinct ps

/-- Check whether a finite point list is non-collinear (has some non-collinear triple). -/
def isNonCollinear (pts : List Pt2) : Bool :=
  pts.any fun a => pts.any fun b => pts.any fun c => !(collinear3 a b c)

/-- True iff no third point r != p, q is collinear with p and q. -/
def isOrdinaryPair (pts : List Pt2) (p q : Pt2) : Bool :=
  p != q && pts.all fun r => r == p || r == q || !(collinear3 p q r)

/-- Count unordered ordinary pairs (each ordinary line corresponds to 1 unordered pair). -/
def countOrdinaryAux (allPts : List Pt2) : List Pt2 → Nat
  | [] => 0
  | p :: rest =>
      let here := (rest.filter (fun q => isOrdinaryPair allPts p q)).length
      here + countOrdinaryAux allPts rest

def ordinaryLineCount (pts : List Pt2) : Nat :=
  countOrdinaryAux pts pts

theorem nonCollinear_nil : isNonCollinear [] = false := rfl

theorem nonCollinear_singleton (a : Pt2) : isNonCollinear [a] = false := by
  simp [isNonCollinear, collinear3_refl_left]

theorem nonCollinear_pair (a b : Pt2) : isNonCollinear [a, b] = false := by
  simp [isNonCollinear, collinear3, det2_self_left, det2_self_right, det2_self_outer]

/-- Universal structural theorem (no decide): any non-collinear list has length >= 3. -/
theorem nonCollinear_length_ge_three (pts : List Pt2) (h : isNonCollinear pts = true) :
    3 ≤ pts.length := by
  cases pts with
  | nil => simp [nonCollinear_nil] at h
  | cons a t1 =>
    cases t1 with
    | nil => simp [nonCollinear_singleton] at h
    | cons b t2 =>
      cases t2 with
      | nil => simp [nonCollinear_pair] at h
      | cons c t3 => simp

-- ============================================================================
-- M2: Near-Pencil Family (Universal) & Sharp Integer Witnesses (n = 3..9, 12)
-- ============================================================================

def axisPoints : Nat → List Pt2
  | 0 => []
  | k + 1 => ((k : Int), (0 : Int)) :: axisPoints k

def nearPencil (n : Nat) : List Pt2 :=
  ((0 : Int), (1 : Int)) :: axisPoints (n - 1)

theorem axisPoints_length (k : Nat) : (axisPoints k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [axisPoints, ih]

/-- Universal cardinality theorem for near-pencil (no decide). -/
theorem nearPencil_length (n : Nat) (hn : 1 ≤ n) : (nearPencil n).length = n := by
  simp [nearPencil, axisPoints_length]
  omega

/-- Sharp integer-coordinate witnesses attaining OEIS A003034(n) for rational-realizable n <= 12. -/
def witness3 : List Pt2 := [(0, 0), (1, 0), (0, 1)]
def witness4 : List Pt2 := [(0, 0), (1, 0), (2, 0), (0, 1)]
def witness5 : List Pt2 := [(0, 0), (1, 0), (2, 0), (3, 0), (0, 1)]
def witness6 : List Pt2 := [(0, 0), (0, 3), (0, 2), (3, 0), (4, 0), (2, 1)]
def witness7_km : List Pt2 := [(0, 0), (0, 15), (0, 10), (15, 0), (20, 0), (10, 5), (12, 6)]
def witness8_b8 : List Pt2 := [(0, 0), (120, 0), (84, 84), (0, 105), (420, 0), (0, 280), (168, 168), (-840, 840)]
def witness9_cpsat : List Pt2 := [(2, 0), (2, 2), (2, 4), (3, 1), (3, 2), (3, 3), (4, 0), (4, 2), (4, 4)]
def witness12_b12 : List Pt2 :=
  [(4680, 0), (0, 4095), (-5040, 5040), (-8190, 0), (0, -10920), (7280, -7280),
   (21840, 0), (0, 13104), (-32760, 32760), (131040, -65520), (8190, 8190), (-9360, 18720)]

-- Finite witness verifications (explicitly checked via decide on finite integer lists):
theorem witness3_valid :
    witness3.length = 3 ∧ allDistinct witness3 = true ∧ isNonCollinear witness3 = true ∧
    ordinaryLineCount witness3 = 3 := by decide

theorem witness4_valid :
    witness4.length = 4 ∧ allDistinct witness4 = true ∧ isNonCollinear witness4 = true ∧
    ordinaryLineCount witness4 = 3 := by decide

theorem witness5_valid :
    witness5.length = 5 ∧ allDistinct witness5 = true ∧ isNonCollinear witness5 = true ∧
    ordinaryLineCount witness5 = 4 := by decide

theorem witness6_valid :
    witness6.length = 6 ∧ allDistinct witness6 = true ∧ isNonCollinear witness6 = true ∧
    ordinaryLineCount witness6 = 3 := by decide

theorem witness7_km_valid :
    witness7_km.length = 7 ∧ allDistinct witness7_km = true ∧ isNonCollinear witness7_km = true ∧
    ordinaryLineCount witness7_km = 3 := by decide

theorem witness8_b8_valid :
    witness8_b8.length = 8 ∧ allDistinct witness8_b8 = true ∧ isNonCollinear witness8_b8 = true ∧
    ordinaryLineCount witness8_b8 = 4 := by decide

theorem witness9_cpsat_valid :
    witness9_cpsat.length = 9 ∧ allDistinct witness9_cpsat = true ∧ isNonCollinear witness9_cpsat = true ∧
    ordinaryLineCount witness9_cpsat = 6 := by decide

theorem witness12_b12_valid :
    witness12_b12.length = 12 ∧ allDistinct witness12_b12 = true ∧ isNonCollinear witness12_b12 = true ∧
    ordinaryLineCount witness12_b12 = 6 := by decide

-- ============================================================================
-- M3: Kelly-Moser 3n/7 Double-Counting Closure, Divergence & f(7) = 3
-- ============================================================================

/-- Universal double-counting closure (no decide): attachment lower/upper bounds imply 3n <= 7*t2. -/
theorem kelly_moser_double_count_closure (n t2 attachSum : Nat)
    (hLower : 3 * n ≤ attachSum) (hUpper : attachSum ≤ 7 * t2) :
    3 * n ≤ 7 * t2 := by
  omega

/-- Universal Motzkin divergence (parts.i) from Kelly-Moser 3n/7 (no decide). -/
theorem kelly_moser_implies_divergence (f : Nat → Nat)
    (hKM : ∀ n, 3 ≤ n → 3 * n ≤ 7 * f n) :
    ∀ M, ∃ N, ∀ n, N ≤ n → M ≤ f n := by
  intro M
  refine ⟨max 3 (7 * M), ?_⟩
  intro n hn
  have h3 : 3 ≤ n := Nat.le_trans (Nat.le_max_left 3 (7 * M)) hn
  have hM : 7 * M ≤ n := Nat.le_trans (Nat.le_max_right 3 (7 * M)) hn
  have hkm := hKM n h3
  omega

/-- Universal f(7) >= 3 from Kelly-Moser (no decide). -/
theorem kelly_moser_implies_f7_ge_3 (f : Nat → Nat)
    (hKM : ∀ n, 3 ≤ n → 3 * n ≤ 7 * f n) :
    3 ≤ f 7 := by
  have h := hKM 7 (by omega)
  omega

/-- Universal f(7) = 3 closure combining lower bound and upper witness (no decide). -/
theorem f7_eq_3_of_bounds (f : Nat → Nat)
    (hKM : ∀ n, 3 ≤ n → 3 * n ≤ 7 * f n)
    (hUpper : f 7 ≤ 3) :
    f 7 = 3 := by
  have hLow := kelly_moser_implies_f7_ge_3 f hKM
  omega

-- ============================================================================
-- M4: Csima-Sawyer (6n/13) & Green-Tao (n/2, 3*floor(n/4)) Open-Lemma Interfaces
-- ============================================================================

def CsimaSawyerClaim (f : Nat → Nat) : Prop :=
  ∀ n, 8 ≤ n → 6 * n ≤ 13 * f n

def GreenTaoClaim (f : Nat → Nat) : Prop :=
  ∃ N, ∀ n, N ≤ n → n ≤ 2 * f n

def GreenTaoOddClaim (f : Nat → Nat) : Prop :=
  ∃ N, ∀ n, N ≤ n → n % 2 = 1 → 3 * (n / 4) ≤ f n

def EvenUpperBoundClaim (f : Nat → Nat) : Prop :=
  ∃ N, ∀ n, N ≤ n → n % 2 = 0 → 2 * f n ≤ n

/-- Universal hierarchy: Csima-Sawyer implies Kelly-Moser for n >= 8 (no decide). -/
theorem csima_sawyer_implies_kelly_moser (n fn : Nat)
    (hCS : 6 * n ≤ 13 * fn) : 3 * n ≤ 7 * fn := by
  omega

/-- Universal hierarchy: Green-Tao implies Csima-Sawyer (no decide). -/
theorem green_tao_implies_csima_sawyer (n fn : Nat)
    (hGT : n ≤ 2 * fn) : 6 * n ≤ 13 * fn := by
  omega

/-- Universal exactness bridge for large even n (no decide). -/
theorem green_tao_even_exact_bridge (f : Nat → Nat)
    (hL : GreenTaoClaim f) (hU : EvenUpperBoundClaim f) :
    ∃ N, ∀ n, N ≤ n → n % 2 = 0 → 2 * f n = n := by
  rcases hL with ⟨N1, h1⟩
  rcases hU with ⟨N2, h2⟩
  refine ⟨max N1 N2, ?_⟩
  intro n hn heven
  have hlo := h1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
  have hhi := h2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn) heven
  omega

-- ============================================================================
-- M5: Melchior Barrier & CP-SAT Small-n (n <= 12) Contract
-- ============================================================================

/-- Melchior's inequality alone yields t2 >= 3 universally (no decide). -/
theorem melchior_implies_ge_3 (t2 excess : Nat) (hM : 3 + excess ≤ t2) : 3 ≤ t2 := by
  omega

/-- Exact negative barrier at n = 9: (t2 = 3, t3 = 11) satisfies pair-cover C(9,2)=36
    and Melchior (t2 >= 3), yet violates Kelly-Moser 3*9 <= 7*3. -/
theorem melchior_insufficient_for_km_at_9 :
    ∃ t2 t3 : Nat, t2 * 1 + t3 * 3 = 9 * 8 / 2 ∧ 3 ≤ t2 ∧ ¬ (3 * 9 ≤ 7 * t2) := by
  exact ⟨3, 11, by omega, by omega, by omega⟩

/-- OEIS A003034 values for n = 3..12 satisfy Kelly-Moser (3n/7) and Csima-Sawyer (6n/13, n>=8). -/
def a003034 : Nat → Nat
  | 3 => 3
  | 4 => 3
  | 5 => 4
  | 6 => 3
  | 7 => 3
  | 8 => 4
  | 9 => 6
  | 10 => 5
  | 11 => 6
  | 12 => 6
  | _ => 0

theorem a003034_satisfies_km_and_cs_le_12 :
    (∀ n, 3 ≤ n → n ≤ 12 → 3 * n ≤ 7 * a003034 n) ∧
    (∀ n, 8 ≤ n → n ≤ 12 → 6 * n ≤ 13 * a003034 n) := by
  constructor
  · intro n hlo hhi
    match n with
    | 0 | 1 | 2 => omega
    | 3 => simp [a003034]
    | 4 => simp [a003034]
    | 5 => simp [a003034]
    | 6 => simp [a003034]
    | 7 => simp [a003034]
    | 8 => simp [a003034]
    | 9 => simp [a003034]
    | 10 => simp [a003034]
    | 11 => simp [a003034]
    | 12 => simp [a003034]
    | _ + 13 => omega
  · intro n hlo hhi
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => omega
    | 8 => simp [a003034]
    | 9 => simp [a003034]
    | 10 => simp [a003034]
    | 11 => simp [a003034]
    | 12 => simp [a003034]
    | _ + 13 => omega

end Erdos210PalomarM1M5
