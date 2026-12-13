module

public import LegendreConjecture.ExactCosineCriterion
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exact prime counts from cosine moments between consecutive squares -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.ExactCosineCriterion

open OneSidedZeros (squareCenter)
open PrimePowerFilter Real
open scoped ArithmeticFunction Matrix

/-- The interior integers in increasing order. -/
def cosineMomentIndex (n : ℕ) (i : Fin (2 * n)) : ℕ :=
  n ^ 2 + 1 + i.val

private theorem cosineMomentIndex_mem (n : ℕ) (i : Fin (2 * n)) :
    cosineMomentIndex n i ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2) := by
  rw [Finset.mem_Ioo, show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring, cosineMomentIndex]
  have hi := i.isLt
  omega

private theorem cosineMomentIndex_injective (n : ℕ) : Function.Injective (cosineMomentIndex n) :=
  fun _ _ h ↦ Fin.ext (Nat.add_left_cancel h)

/-- The filtered von Mangoldt mass at an interior integer. -/
def cosineMomentWeight (n : ℕ) (i : Fin (2 * n)) : ℝ :=
  let m := cosineMomentIndex n i
  arithmeticWeight n m * Λ m * notch n m

private theorem cosineMomentWeight_eq_zero_of_not_prime {n : ℕ} {i : Fin (2 * n)}
    (hi : ¬ (cosineMomentIndex n i).Prime) : cosineMomentWeight n i = 0 := by
  unfold cosineMomentWeight
  by_cases hpow : IsPrimePow (cosineMomentIndex n i)
  · have hz := notch_eq_zero_of_mem_properPrimePowers
      (Finset.mem_filter.mpr ⟨cosineMomentIndex_mem n i, hi, hpow⟩)
    simp [hz]
  · simp [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpow]

theorem cosineMomentWeight_pos_iff_prime {n : ℕ} (hn : 2 ≤ n) (i : Fin (2 * n)) :
    0 < cosineMomentWeight n i ↔ (cosineMomentIndex n i).Prime := by
  constructor
  · intro h
    by_contra hnprime
    exact h.ne' (cosineMomentWeight_eq_zero_of_not_prime hnprime)
  · intro hi
    have hm := cosineMomentIndex_mem n i
    exact mul_pos (mul_pos (arithmeticWeight_pos hm)
      (ArithmeticFunction.vonMangoldt_pos_iff.mpr hi.isPrimePow)) (notch_pos_of_prime hn hm hi)

private theorem logRatio_ne_neg {n a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    logRatio n a ≠ -logRatio n b := by
  have hc : 0 < squareCenter n := by
    unfold squareCenter
    positivity
  have ha' : 0 < (a : ℝ) / squareCenter n := div_pos (by exact_mod_cast ha) hc
  have hb' : 0 < (b : ℝ) / squareCenter n := div_pos (by exact_mod_cast hb) hc
  intro h
  have hadd : logRatio n a + logRatio n b = 0 := by rw [h, neg_add_cancel]
  have hprod : (a : ℝ) / squareCenter n * ((b : ℝ) / squareCenter n) = 1 := by
    simpa only [exp_add, logRatio, exp_log ha', exp_log hb', exp_zero] using congrArg exp hadd
  rw [div_mul_div_comm, div_eq_iff (mul_ne_zero hc.ne' hc.ne'), one_mul] at hprod
  have hcast : (4 : ℝ) * a * b = (2 * ((n : ℝ) ^ 2 + n) + 1) ^ 2 := by
    unfold squareCenter at hprod
    calc
      (4 : ℝ) * a * b = 4 * ((a : ℝ) * b) := by ring
      _ = (2 * ((n : ℝ) ^ 2 + n) + 1) ^ 2 := by
        rw [hprod]
        ring
  have heq : 4 * a * b = (2 * (n ^ 2 + n) + 1) ^ 2 := by exact_mod_cast hcast
  have hodd : Odd (2 * (n ^ 2 + n) + 1) := ⟨n ^ 2 + n, rfl⟩
  have heven : Even (4 * a * b) := ⟨2 * a * b, by ring⟩
  rw [heq] at heven
  exact (Nat.not_even_iff_odd.mpr hodd.pow) heven

/-- The cosine of the normalized log offset of an interior integer. -/
def cosineMomentNode (n : ℕ) (i : Fin (2 * n)) : ℝ :=
  cos (logRatio n (cosineMomentIndex n i) / windowRadius n)

/-- Distinct interior integers give distinct cosine nodes, despite cosine being even. -/
theorem cosineMomentNode_injective (n : ℕ) : Function.Injective (cosineMomentNode n) := by
  have hw := windowRadius_pos n
  have hmem (i : Fin (2 * n)) : |logRatio n (cosineMomentIndex n i) / windowRadius n| ∈
      Set.Icc 0 π := by
    have hlt : |logRatio n (cosineMomentIndex n i) / windowRadius n| < 1 := by
      rw [abs_div, abs_of_pos hw, div_lt_iff₀ hw, one_mul]
      exact abs_logRatio_lt_windowRadius (cosineMomentIndex_mem n i)
    exact ⟨abs_nonneg _, hlt.le.trans (by linarith only [pi_gt_three])⟩
  intro i j hij
  have heq := injOn_cos (hmem i) (hmem j) (by simpa only [cos_abs, cosineMomentNode] using hij)
  simp only [abs_div, abs_of_pos hw, div_left_inj₀ hw.ne'] at heq
  have hpos (k : Fin (2 * n)) : 0 < cosineMomentIndex n k :=
    (Nat.zero_le _).trans_lt (Finset.mem_Ioo.mp (cosineMomentIndex_mem n k)).1
  rcases abs_eq_abs.mp heq with h | h
  · have hc : 0 < squareCenter n := by
      unfold squareCenter
      positivity
    have harg (k : Fin (2 * n)) : (cosineMomentIndex n k : ℝ) / squareCenter n ∈ Set.Ioi 0 :=
      div_pos (by exact_mod_cast hpos k) hc
    apply cosineMomentIndex_injective n
    have hinteger := (div_left_inj₀ hc.ne').mp (log_injOn_pos (harg i) (harg j) h)
    exact_mod_cast hinteger
  · exact (logRatio_ne_neg (hpos i) (hpos j) h).elim

/-- The power moments of the weighted cosine nodes. -/
def cosineMoment (n k : ℕ) : ℝ :=
  ∑ i : Fin (2 * n), cosineMomentWeight n i * cosineMomentNode n i ^ k

/-- The square Hankel matrix whose entries are the moments at the summed indices. -/
def cosineMomentMatrix (n : ℕ) : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.of fun i j ↦ cosineMoment n (i.val + j.val)

theorem cosineMomentMatrix_eq_vandermonde (n : ℕ) :
    cosineMomentMatrix n = (Matrix.vandermonde (cosineMomentNode n))ᵀ *
      Matrix.diagonal (cosineMomentWeight n) * Matrix.vandermonde (cosineMomentNode n) := by
  ext i j
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp only [cosineMomentMatrix, Matrix.of_apply, cosineMoment, Matrix.transpose_apply,
    Matrix.diagonal_mul, Matrix.vandermonde_apply, pow_add]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- For each anchor `n ≥ 2`, the rank recovers the exact number of interior primes. -/
theorem rank_cosineMomentMatrix {n : ℕ} (hn : 2 ≤ n) :
    (cosineMomentMatrix n).rank = (primesBetweenSquares n).card := by
  classical
  let V := Matrix.vandermonde (cosineMomentNode n)
  have hV : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr (cosineMomentNode_injective n)
  have hVT : Vᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  rw [cosineMomentMatrix_eq_vandermonde]
  change (Vᵀ * Matrix.diagonal (cosineMomentWeight n) * V).rank = _
  rw [Matrix.rank_mul_eq_left_of_det_ne_zero V _ hV,
    Matrix.rank_mul_eq_right_of_det_ne_zero Vᵀ _ hVT, Matrix.rank_diagonal, Fintype.card_subtype]
  have hweight (i : Fin (2 * n)) : cosineMomentWeight n i ≠ 0 ↔ (cosineMomentIndex n i).Prime :=
    ⟨fun h ↦ by_contra fun hnprime ↦ h (cosineMomentWeight_eq_zero_of_not_prime hnprime),
      fun h ↦ ((cosineMomentWeight_pos_iff_prime hn i).mpr h).ne'⟩
  refine Finset.card_bij (fun i _ ↦ cosineMomentIndex n i) ?_ ?_ ?_
  · intro i hi
    exact mem_primesBetweenSquares.mpr
      ⟨Finset.mem_Ioo.mp (cosineMomentIndex_mem n i), (hweight i).mp (Finset.mem_filter.mp hi).2⟩
  · exact fun i _ j _ h ↦ cosineMomentIndex_injective n h
  · intro p hp
    obtain ⟨⟨hlo, hhi⟩, hprime⟩ := mem_primesBetweenSquares.mp hp
    rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring] at hhi
    let i : Fin (2 * n) := ⟨p - (n ^ 2 + 1), by omega⟩
    have hi : cosineMomentIndex n i = p := by
      change n ^ 2 + 1 + (p - (n ^ 2 + 1)) = p
      omega
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hweight i).mpr (hi.symm ▸ hprime)⟩, hi⟩

end LegendreConjecture.ExactCosineCriterion

/-- info: 'LegendreConjecture.ExactCosineCriterion.cosineMomentWeight_pos_iff_prime' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.cosineMomentWeight_pos_iff_prime

/-- info: 'LegendreConjecture.ExactCosineCriterion.cosineMomentNode_injective' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.cosineMomentNode_injective

/-- info: 'LegendreConjecture.ExactCosineCriterion.cosineMomentMatrix_eq_vandermonde' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.cosineMomentMatrix_eq_vandermonde

/-- info: 'LegendreConjecture.ExactCosineCriterion.rank_cosineMomentMatrix' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.rank_cosineMomentMatrix
