module

public import LegendreConjecture.UniformWindows
import all LegendreConjecture.OneSidedZeros
import Mathlib.Tactic.Linarith

/-! A weighted error bound on the full cutoff interval forces a large zero signal. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Real MeasureTheory

/-- The average uses all cutoff ratios, with total weight one. -/
@[expose] noncomputable def cutoffAverage (n : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..2 * π, weight t * zeroSignal n t

/-- The full average is a single finite sum. The endpoint at height 2πT has weight zero. -/
theorem cutoffAverage_eq_sum (n : ℕ) :
    cutoffAverage n = ∑ z ∈ zerosThroughWindow n (2 * π),
      ((2 * π - z.im / height n + sin (z.im / height n)) / (2 * π)) *
      ((analyticOrderNatAt riemannZeta z : ℝ) * cos (z.im * log (squareCenter n)) /
        height n) := by
  let a (z : ℂ) := (analyticOrderNatAt riemannZeta z : ℝ) *
    cos (z.im * log (squareCenter n)) / height n
  let S (z : ℂ) := {r : ℝ | z.im ≤ r * height n}
  have hT : 0 < height n := by unfold height; positivity
  unfold cutoffAverage zeroSignal zeroSignalThrough
  rw [intervalIntegral.integral_of_le (by positivity)]
  simp_rw [Finset.mul_sum, ← Set.indicator_mul_right]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro z hz
    simp only [zerosThroughWindow, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
    obtain ⟨_,hz0,hz1⟩ := hz
    have h0 := div_pos hz0 hT
    have h1 := (div_le_iff₀ hT).mpr hz1
    have he : Set.Ioc 0 (2 * π) ∩ S z = Set.Icc (z.im / height n) (2 * π) := by
      ext t
      change (0 < t ∧ t ≤ 2 * π) ∧ z.im ≤ t * height n ↔
        z.im / height n ≤ t ∧ t ≤ 2 * π
      rw [← div_le_iff₀ hT]
      exact ⟨fun h ↦ ⟨h.2,h.1.2⟩, fun h ↦ ⟨⟨h0.trans_le h.1,h.2⟩,h.1⟩⟩
    change (∫ t in Set.Ioc 0 (2 * π), (S z).indicator (fun r ↦ weight r * a z) t) =
      _ * a z
    rw [setIntegral_indicator (show MeasurableSet (S z) from measurable_cutoff n z),
      he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h1,
      intervalIntegral.integral_mul_const, integral_weight, sin_two_pi, zero_sub, sub_neg_eq_add]
  · intro z _
    exact (((continuous_weight.mul_const (a z)).intervalIntegrable
      (μ := volume) 0 (2 * π)).1).indicator (measurable_cutoff n z)

private theorem weighted_integrable (n : ℕ) :
    IntervalIntegrable (fun t ↦ weight t * zeroSignal n t) volume 0 (2 * π) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  have hi : IntegrableOn (zeroSignal n) (Set.Ioc (0 : ℝ) (2 * π)) := by
    unfold zeroSignal zeroSignalThrough
    apply integrable_finsetSum
    intro z _
    exact (integrable_const _).indicator (measurable_cutoff n z)
  apply hi.bdd_mul (c := 1 / π) continuous_weight.aestronglyMeasurable
  exact ae_of_all _ fun t ↦ by
    simpa [Real.norm_of_nonneg (weight_nonnegative t)] using weight_le t

private theorem weight_mass : (∫ t in (0 : ℝ)..2 * π, weight t) = 1 := by
  rw [integral_weight]
  simp [sin_two_pi, pi_ne_zero]

/-- Integrating the sharp discrepancy leaves the full signed arithmetic sum. -/
theorem integrated_discrepancy (η : ℝ → ℝ) (n : ℕ) :
    let f := fun t ↦ weight t * (1 - primeSignal η n t - 2 * zeroSignal n t)
    IntervalIntegrable f volume 0 (2 * π) ∧
      (∫ t in (0 : ℝ)..2 * π, f t) =
        1 - (∑ m ∈ primeTerms n, primeWeight η n m * fullKernel (logOffset n m)) -
          2 * cutoffAverage n := by
  intro f
  have hprime : Continuous (fun t ↦ weight t * primeSignal η n t) :=
    continuous_weight.mul (continuous_primeSignal η n)
  have hdiff : Continuous (fun t ↦ weight t - weight t * primeSignal η n t) :=
    continuous_weight.sub hprime
  have heq : (∫ t in (0 : ℝ)..2 * π, weight t * primeSignal η n t) =
      ∑ m ∈ primeTerms n, primeWeight η n m * fullKernel (logOffset n m) := by
    simp only [primeSignal, Finset.mul_sum]
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro m _
      simp_rw [mul_left_comm (weight _) (primeWeight η n m),
        intervalIntegral.integral_const_mul, fullKernel]
    · intro m _
      exact (continuous_weight.mul ((continuous_kernel _).const_mul _)).intervalIntegrable _ _
  have hf : f = fun t ↦ weight t - weight t * primeSignal η n t -
      2 * (weight t * zeroSignal n t) := by
    funext t
    unfold f
    ring
  have hd := hdiff.intervalIntegrable (μ := volume) 0 (2 * π)
  have hw := (weighted_integrable n).const_mul (2 : ℝ)
  rw [hf]
  refine ⟨hd.sub hw, ?_⟩
  rw [intervalIntegral.integral_sub hd hw, intervalIntegral.integral_sub
    (continuous_weight.intervalIntegrable _ _) (hprime.intervalIntegrable _ _),
    weight_mass, heq, intervalIntegral.integral_const_mul, cutoffAverage]

/-- Keeping the complete finite sum retains the loss from exterior prime powers. -/
theorem cutoffAverage_kernel_sum {η : ℝ → ℝ} {n : ℕ} {ε : ℝ}
    (herr : ∀ t ∈ Set.Icc (0 : ℝ) (2 * π),
      weight t * (1 - primeSignal η n t - 2 * zeroSignal n t) ≤ ε) :
    1 - 2 * π * ε ≤ 2 * cutoffAverage n +
      ∑ m ∈ primeTerms n, primeWeight η n m * fullKernel (logOffset n m) := by
  obtain ⟨hi,he⟩ := integrated_discrepancy η n
  have h := intervalIntegral.integral_mono_on (by positivity) hi intervalIntegrable_const herr
  rw [he, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
  linarith only [h]

/-- The spectral deficit gives a quantitative lower bound for prime mass. -/
theorem cutoffAverage_prime_mass {B : ℝ} {η : ℝ → ℝ} {n : ℕ} {ε : ℝ} (hn : 1 ≤ n)
    (hη : BumpBounds η)
    (hb : (∑ m ∈ Finset.Ioc (n ^ 2) (n ^ 2 + 2 * n) with ¬ m.Prime,
      ArithmeticFunction.vonMangoldt m) ≤ B)
    (herr : ∀ t ∈ Set.Icc (0 : ℝ) (2 * π),
      weight t * (1 - primeSignal η n t - 2 * zeroSignal n t) ≤ ε) :
    1 - B / n - 2 * π * ε ≤ 2 * cutoffAverage n +
      (∑ p ∈ primesBetweenSquares n, log p) / n := by
  have hu := (fullKernel_sum_le_interior η n hη.nonneg).trans
    (interior_sum_le_prime_mass hη.nonneg hη.le_one hn hb)
  linarith only [cutoffAverage_kernel_sum herr, hu]

/-- An empty interval forces the weighted average up to one half, subject to
the proper-power budget and the weighted discrepancy of the sharp formula. -/
theorem cutoffAverage_lower {η : ℝ → ℝ} {n : ℕ} {ε : ℝ} (hn : 1 ≤ n)
    (hη : BumpBounds η) (he : emptyInterval n)
    (herr : ∀ t ∈ Set.Icc (0 : ℝ) (2 * π),
      weight t * (1 - primeSignal η n t - 2 * zeroSignal n t) ≤ ε) :
    1 - properPowerBound n - 2 * π * ε ≤ 2 * cutoffAverage n := by
  simpa [he.primes_eq_empty, properPowerBound, squarePrimePowerBudget] using
    cutoffAverage_prime_mass hn hη (sum_vonMangoldt_nonprime_between_squares_le n) herr

theorem cutoffAverage_le {n : ℕ} {b : ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) (2 * π), zeroSignal n t ≤ b) : cutoffAverage n ≤ b := by
  calc
    _ ≤ ∫ t in (0 : ℝ)..2 * π, weight t * b := by
      apply intervalIntegral.integral_mono_on (by positivity) (weighted_integrable n)
        ((continuous_weight.mul_const _).intervalIntegrable _ _)
      exact fun t ht ↦ mul_le_mul_of_nonneg_left (h t ht) (weight_nonnegative t)
    _ = b := by rw [intervalIntegral.integral_mul_const, weight_mass, one_mul]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.cutoffAverage_lower' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.cutoffAverage_lower

/-- info: 'LegendreConjecture.OneSidedZeros.cutoffAverage_eq_sum' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.cutoffAverage_eq_sum
