module

public import LegendreConjecture.PrimePowerFilter
public import LegendreConjecture.VerticalWeight

/-!
# An exact one-sided cosine criterion for Legendre's conjecture

The prime-detecting inequality is equivalent to the existence of a prime in
the open square interval under the identity `ExplicitFormula`.
-/

@[expose] public section

noncomputable section

namespace LegendreConjecture.ExactCosineCriterion

open MeasureTheory OneSidedZeros PrimePowerFilter Real
open scoped ArithmeticFunction

/-- The log offset of the upper square from the half-integer center. -/
def windowRadius (n : ℕ) : ℝ :=
  log (((n : ℝ) + 1) ^ 2 / squareCenter n)

/-- The base frequency weight supported on `[0, 1]`. -/
def Q (z : ℝ) : ℝ :=
  if z < 0 then 0 else if z ≤ 1 / 2 then 1 - 3 * z / 2
  else if z ≤ 1 then (1 - z) ^ 2 / (2 * z) else 0

/-- The supported weight with a squared sinc factor for each proper prime power. -/
def P (n : ℕ) (v : ℝ) : ℝ :=
  Q |v / windowRadius n| * sinc (v / windowRadius n) *
    ∏ j ∈ properPrimePowers n, sinc (π * (v / logRatio n j)) ^ 2

/-- The squared sinc factors give two copies of each box half-width. -/
def boxWidths (n : ℕ) : List ℝ :=
  (properPrimePowers n).sort.flatMap fun j ↦
    List.replicate 2 (π * windowRadius n / |logRatio n j|)

/-- The base cosine kernel convolved with all the normalized boxes. -/
def K (n : ℕ) : ℝ → ℝ :=
  uniformBoxConvolutions (boxWidths n) baseVerticalKernel

/-- The raw cosine sum of positive-imaginary zeta zeros through cutoff `V`. -/
def C (n : ℕ) (V : ℝ) : ℝ :=
  ∑ z ∈ (finite_positive_zeta_zeros V).toFinset,
    (analyticOrderNatAt riemannZeta z : ℝ) * cos (z.im * log (squareCenter n))

/-- The one-sided zero integral with the difference of translates of `K`. -/
def Z (n : ℕ) : ℝ :=
  let w := windowRadius n
  ∫ V in Set.Ioi 0, 2 * w ^ 2 * C n V * (K n (w * V - 1) - K n (w * V + 1))

/-- The main-term integral over the supported log-offset window. -/
def M (n : ℕ) : ℝ :=
  let w := windowRadius n
  ∫ v in (-w)..w,
    let u := log (squareCenter n) + v
    P n v * (exp (u / 2) - exp (-(u / 2)) / (exp (2 * u) - 1))

def arithmeticWeight (n m : ℕ) : ℝ :=
  let t := logRatio n m / windowRadius n
  Q |t| * sinc t / sqrt m

/-- The explicit formula identity assumed at a single anchor. -/
def ExplicitFormula (n : ℕ) : Prop :=
  M n - Z n = ∑ m ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2),
    arithmeticWeight n m * Λ m * notch n m

private theorem squareCenter_pos (n : ℕ) : 0 < squareCenter n := by
  unfold squareCenter
  positivity

theorem windowRadius_pos (n : ℕ) : 0 < windowRadius n := by
  apply log_pos
  rw [lt_div_iff₀ (squareCenter_pos n), one_mul, squareCenter]
  nlinarith only [Nat.cast_nonneg (α := ℝ) n]

/-- Every integer strictly between the squares is strictly inside the log window. -/
theorem abs_logRatio_lt_windowRadius {n m : ℕ}
    (hm : m ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2)) :
    |logRatio n m| < windowRadius n := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hm
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt hlo
  have hx := squareCenter_pos n
  have hu : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
  have hmin : (n : ℝ) ^ 2 + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hlo
  have hmax : (m : ℝ) < ((n : ℝ) + 1) ^ 2 := by exact_mod_cast hhi
  have hcenter_sq : squareCenter n ^ 2 =
      ((n : ℝ) ^ 2 + 1) * ((n : ℝ) + 1) ^ 2 - n - 3 / 4 := by
    unfold squareCenter
    ring
  have hprod : squareCenter n ^ 2 < (m : ℝ) * ((n : ℝ) + 1) ^ 2 := by
    calc
      squareCenter n ^ 2 < ((n : ℝ) ^ 2 + 1) * ((n : ℝ) + 1) ^ 2 := by
        rw [hcenter_sq]
        linarith only [Nat.cast_nonneg (α := ℝ) n]
      _ ≤ (m : ℝ) * ((n : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_right hmin hu.le
  rw [abs_lt, logRatio, windowRadius]
  constructor
  · rw [← log_inv, inv_div]
    apply log_lt_log (div_pos hx hu)
    rw [div_lt_div_iff₀ hu hx, ← pow_two]
    exact hprod
  · exact log_lt_log (div_pos hm0 hx) (div_lt_div_of_pos_right hmax hx)

/-- An integer has a nonzero log offset from the half-integer center. -/
theorem logRatio_ne_zero {n m : ℕ} (hm : 0 < m) : logRatio n m ≠ 0 := by
  have hx := squareCenter_pos n
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast hm
  intro h
  have heq : (m : ℝ) / squareCenter n = 1 := by
    rw [← exp_log (div_pos hm0 hx), ← logRatio, h, exp_zero]
  have hcenter : (m : ℝ) = squareCenter n := by
    simpa only [one_mul] using (div_eq_iff hx.ne').mp heq
  unfold squareCenter at hcenter
  by_cases hlo : m ≤ n ^ 2 + n
  · have hreal : (m : ℝ) ≤ (n : ℝ) ^ 2 + n := by exact_mod_cast hlo
    linarith only [hcenter, hreal]
  · have hhi : n ^ 2 + n + 1 ≤ m := by omega
    have hreal : (n : ℝ) ^ 2 + n + 1 ≤ m := by exact_mod_cast hhi
    linarith only [hcenter, hreal]

private theorem Q_pos {z : ℝ} (hz₀ : 0 ≤ z) (hz₁ : z < 1) : 0 < Q z := by
  unfold Q
  rw [ite_eq_right (not_lt.mpr hz₀)]
  split
  · linarith
  · rw [ite_eq_left hz₁.le]
    have hz : 0 < z := by linarith
    exact div_pos (pow_pos (sub_pos.mpr hz₁) 2) (by positivity)

theorem arithmeticWeight_pos {n m : ℕ}
    (hm : m ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2)) : 0 < arithmeticWeight n m := by
  have ht : |logRatio n m / windowRadius n| < 1 := by
    rw [abs_div, abs_of_pos (windowRadius_pos n), div_lt_iff₀ (windowRadius_pos n), one_mul]
    exact abs_logRatio_lt_windowRadius hm
  have hm0 : 0 < (m : ℝ) := by
    exact_mod_cast (Nat.zero_le _).trans_lt (Finset.mem_Ioo.mp hm).1
  exact div_pos (mul_pos (Q_pos (abs_nonneg _) ht)
    (sinc_pos (ht.trans (by linarith [pi_gt_three]))))
    (sqrt_pos.mpr hm0)

private theorem boxWidths_pos (n : ℕ) : ∀ A ∈ boxWidths n, 0 < A := by
  intro A hA
  obtain ⟨j, hj, hjA⟩ := List.mem_flatMap.mp hA
  have hjI := (Finset.mem_filter.mp ((Finset.mem_sort (· ≤ ·)).mp hj)).1
  have hj0 : 0 < j := (Nat.zero_le _).trans_lt (Finset.mem_Ioo.mp hjI).1
  rw [(List.mem_replicate.mp hjA).2]
  exact div_pos (mul_pos pi_pos (windowRadius_pos n)) (abs_pos.mpr (logRatio_ne_zero hj0))

/-- The difference of translates in the zero integral is nonnegative for `V ≥ 0`. -/
theorem K_sub_nonneg (n : ℕ) {V : ℝ} (hV : 0 ≤ V) :
    0 ≤ K n (windowRadius n * V - 1) - K n (windowRadius n * V + 1) := by
  obtain ⟨hc, he, ha⟩ := baseVerticalKernel_shape
  exact uniformBoxConvolutions_sub_nonneg (boxWidths_pos n) hc he ha
    (mul_nonneg (windowRadius_pos n).le hV) zero_le_one

/-- Under the explicit formula, the strict inequality detects a prime exactly. -/
theorem zero_lt_main_iff_exists_prime {n : ℕ} (hn : 2 ≤ n) (hEF : ExplicitFormula n) :
    Z n < M n ↔ ∃ p ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2), p.Prime := by
  unfold ExplicitFormula at hEF
  rw [← sub_pos, hEF]
  exact weighted_sum_pos_iff_exists_prime hn (arithmeticWeight n)
    (fun _ hm ↦ arithmeticWeight_pos hm)

/-- The conditional inequalities at all anchors from `2` onward characterize Legendre. -/
theorem legendre_iff_forall_zero_lt_main (hEF : ∀ n, 2 ≤ n → ExplicitFormula n) :
    LegendreConjecture ↔ ∀ n, 2 ≤ n → Z n < M n := by
  constructor
  · intro h n hn
    apply (zero_lt_main_iff_exists_prime hn (hEF n hn)).mpr
    simpa only [Finset.mem_Ioo, Set.mem_Ioo] using h n (by omega)
  · intro h n hn
    by_cases h₂ : 2 ≤ n
    · simpa only [Finset.mem_Ioo, Set.mem_Ioo] using
        (zero_lt_main_iff_exists_prime h₂ (hEF n h₂)).mp (h n h₂)
    · obtain rfl : n = 1 := by omega
      exact ⟨2, by decide, Nat.prime_two⟩

end LegendreConjecture.ExactCosineCriterion

/-- info: 'LegendreConjecture.ExactCosineCriterion.abs_logRatio_lt_windowRadius' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.abs_logRatio_lt_windowRadius

/-- info: 'LegendreConjecture.ExactCosineCriterion.K_sub_nonneg' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.K_sub_nonneg

/-- info: 'LegendreConjecture.ExactCosineCriterion.zero_lt_main_iff_exists_prime' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.zero_lt_main_iff_exists_prime

/-- info: 'LegendreConjecture.ExactCosineCriterion.legendre_iff_forall_zero_lt_main' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.legendre_iff_forall_zero_lt_main
