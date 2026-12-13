module

public import LegendreConjecture.PronicSignal
public import LegendreConjecture.WindowEnergy

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A moving-window cancellation criterion for Legendre's conjecture. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Real Finset MeasureTheory intervalIntegral

/-- Prime-side terms whose offsets lie outside the interior band. -/
def exteriorPrimeTerms (n : ℕ) : Finset ℕ :=
  (primeTerms n).filter fun m ↦ 1 < |logOffset n m|

/-- The tent-weighted cosine row condition for the exterior prime-side terms. -/
def movingWindowTentRows (η : ℝ → ℝ) (n : ℕ) (a L M : ℝ) : Prop :=
  let S := exteriorPrimeTerms n
  let b := primeWeight η n
  let u := logOffset n
  ∀ i ∈ S, ∑ j ∈ S, b j *
    |∫ t in a + L / 2 - L..a + L / 2 + L, tentWeight (a + L / 2) L t *
      cos (t * (u i - u j))| ≤ L * M

/-- The energy bound on a prime-free square interval. -/
def movingWindowCancellationBound (η : ℝ → ℝ) (n D : ℕ) (L M ε : ℝ) : ℝ :=
  2 * L * (ε + 4 * squarePrimePowerBudget n / D) ^ 2 +
    (2 / π ^ 2) * L * M * ∑ m ∈ exteriorPrimeTerms n, primeWeight η n m / logOffset n m ^ 2

/-- Separate the interior kernel from the exterior sine polynomial. -/
theorem primeSignal_split (η : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    primeSignal η n t =
      (∑ m ∈ (primeTerms n).filter (fun m ↦ |logOffset n m| ≤ 1),
        primeWeight η n m * kernel (logOffset n m) t) +
      (∑ m ∈ exteriorPrimeTerms n,
        primeWeight η n m * sin (t * logOffset n m) / logOffset n m) / π := by
  let S := exteriorPrimeTerms n
  let b := primeWeight η n
  let u := logOffset n
  unfold primeSignal
  rw [← Finset.sum_filter_add_sum_filter_not (primeTerms n) (fun m ↦ |logOffset n m| ≤ 1)]
  simp only [not_le, add_right_inj]
  change (∑ m ∈ S, b m * kernel (u m) t) = (∑ m ∈ S, b m * sin (t * u m) / u m) / π
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro m hm
  have hm' : 1 < |u m| := (Finset.mem_filter.mp hm).2
  have hu : u m ≠ 0 := by
    intro h
    rw [h, abs_zero] at hm'
    exact (not_lt_of_ge zero_le_one) hm'
  rw [kernel_eq_sin_div hu]
  ring

/-- A prime-free interval bounds the squared positive part of the zero-signal deficit. -/
theorem movingWindow_deficit_le_of_empty {K n D : ℕ} {η : ℝ → ℝ} {a L M ε : ℝ}
    (habc : AbcNineEighths K) (hn : 1 ≤ n) (hDpos : 0 < D)
    (hD : K * 2 ^ 9 * 3 ^ 9 * D ^ 9 ≤ 2 * n)
    (hη : ∀ x, 0 ≤ η x) (hη' : ∀ x, η x ≤ 1)
    (_ha : 1 / 2 ≤ a) (hL : 0 < L) (hε : 0 ≤ ε)
    (hrow : movingWindowTentRows η n a L M)
    (hexplicit : ∀ t ∈ Set.Icc a (a + L),
      1 - primeSignal η n t - ε ≤ 2 * zeroSignalThrough n (a + L) t)
    (hempty : emptyInterval n) :
    (∫ t in a..a + L, (max 0 (1 - 2 * zeroSignalThrough n (a + L) t)) ^ 2) ≤
      movingWindowCancellationBound η n D L M ε := by
  let S := exteriorPrimeTerms n
  let b := primeWeight η n
  let u := logOffset n
  let I (t : ℝ) := ∑ m ∈ (primeTerms n).filter (fun m ↦ |u m| ≤ 1), b m * kernel (u m) t
  let F (t : ℝ) := ∑ m ∈ S, b m * sin (t * u m) / u m
  let C := ε + 4 * squarePrimePowerBudget n / (D : ℝ)
  have hI (t : ℝ) : |I t| ≤ 4 * squarePrimePowerBudget n / D :=
    abs_interior_prime_signal_le_of_abc habc hn hDpos hD hη hη' hempty t
  have hbound (t : ℝ) (ht : t ∈ Set.Icc a (a + L)) :
      (max 0 (1 - 2 * zeroSignalThrough n (a + L) t)) ^ 2 ≤ 2 * C ^ 2 + (2 / π ^ 2) * F t ^ 2 := by
    have h := hexplicit t ht
    rw [primeSignal_split] at h
    change 1 - (I t + F t / π) - ε ≤ _ at h
    have hC : 0 ≤ C := add_nonneg hε ((abs_nonneg _).trans (hI t))
    have hmax : max 0 (1 - 2 * zeroSignalThrough n (a + L) t) ≤ C + |F t / π| := by
      apply max_le (add_nonneg hC (abs_nonneg _))
      have hi := (le_abs_self (I t)).trans (hI t)
      have hf := le_abs_self (F t / π)
      dsimp only [C]
      linarith only [h, hi, hf]
    calc
      _ ≤ (C + |F t / π|) ^ 2 := pow_le_pow_left₀ (le_max_left _ _) hmax _
      _ ≤ 2 * C ^ 2 + 2 * |F t / π| ^ 2 := by nlinarith only [sq_nonneg (C - |F t / π|)]
      _ = _ := by rw [sq_abs, div_pow]; ring
  have hpq : a ≤ a + L := le_add_of_nonneg_right hL.le
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hconstant : IntervalIntegrable (fun _ : ℝ ↦ 2 * C ^ 2) volume a (a + L) :=
    continuous_const.intervalIntegrable _ _
  have henergy : IntervalIntegrable (fun t ↦ (2 / π ^ 2) * F t ^ 2) volume a (a + L) :=
    ((hF.pow 2).const_mul _).intervalIntegrable _ _
  have hdeficit : IntervalIntegrable (fun t ↦ (max 0 (1 - 2 * zeroSignalThrough n (a + L) t)) ^ 2)
      volume a (a + L) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpq]
    have hmeas := measurable_zeroSignalThrough n (a + L)
    have hmeas' : Measurable (fun t ↦ (max 0 (1 - 2 * zeroSignalThrough n (a + L) t)) ^ 2) := by
      fun_prop
    refine ((hconstant.add henergy).1).mono' hmeas'.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbound t ⟨ht.1.le, ht.2⟩
  have hb (m : ℕ) (_ : m ∈ S) : 0 ≤ b m := by
    exact div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hη _)) (sqrt_nonneg _)
  have hmoment : (∫ t in a..a + L, F t ^ 2) ≤ L * M * ∑ m ∈ S, b m / u m ^ 2 :=
    sine_window_second_moment_le_of_tent_rows S b u a L M hL hb hrow
  calc
    _ ≤ ∫ t in a..a + L, 2 * C ^ 2 + (2 / π ^ 2) * F t ^ 2 :=
      integral_mono_on hpq hdeficit (hconstant.add henergy) hbound
    _ = 2 * L * C ^ 2 + (2 / π ^ 2) * (∫ t in a..a + L, F t ^ 2) := by
      rw [integral_add hconstant henergy, intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul]
      ring
    _ ≤ 2 * L * C ^ 2 + (2 / π ^ 2) * (L * M * ∑ m ∈ S, b m / u m ^ 2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hmoment (by positivity)) _
    _ = _ := by unfold movingWindowCancellationBound; dsimp only [C, S, b, u]; ring

/-- Data at one anchor for a window whose deficit exceeds the prime-free bound. -/
structure MovingWindowWitness (K n : ℕ) where
  D : ℕ
  η : ℝ → ℝ
  a : ℝ
  L : ℝ
  M : ℝ
  ε : ℝ
  distance_pos : 0 < D
  distance_scale : K * 2 ^ 9 * 3 ^ 9 * D ^ 9 ≤ 2 * n
  bump_nonneg : ∀ x, 0 ≤ η x
  bump_le_one : ∀ x, η x ≤ 1
  cutoff_start : 1 / 2 ≤ a
  length_pos : 0 < L
  error_nonneg : 0 ≤ ε
  tent_rows : movingWindowTentRows η n a L M
  explicit_formula : ∀ t ∈ Set.Icc a (a + L),
      1 - primeSignal η n t - ε ≤ 2 * zeroSignalThrough n (a + L) t
  deficit_gt :
    movingWindowCancellationBound η n D L M ε <
      ∫ t in a..a + L, (max 0 (1 - 2 * zeroSignalThrough n (a + L) t)) ^ 2

/-- A certified prefix and a moving-window witness at every later anchor imply Legendre. -/
theorem legendre_of_movingWindow_witnesses {K N : ℕ} (habc : AbcNineEighths K)
    (hprefix : LegendreThrough N) (htail : ∀ n, N < n → Nonempty (MovingWindowWitness K n)) :
    LegendreConjecture := by
  apply legendre_of_prefix_and_tail hprefix
  intro n hn
  obtain ⟨w⟩ := htail n hn
  by_contra hempty
  exact w.deficit_gt.not_ge
    (movingWindow_deficit_le_of_empty habc (by omega) w.distance_pos w.distance_scale
      w.bump_nonneg w.bump_le_one w.cutoff_start w.length_pos w.error_nonneg w.tent_rows
      w.explicit_formula hempty)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.movingWindow_deficit_le_of_empty' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.movingWindow_deficit_le_of_empty

/-- info: 'LegendreConjecture.OneSidedZeros.legendre_of_movingWindow_witnesses' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.legendre_of_movingWindow_witnesses
