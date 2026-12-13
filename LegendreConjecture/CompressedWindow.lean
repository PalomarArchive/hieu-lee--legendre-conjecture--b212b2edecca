module

public import LegendreConjecture.OneSidedZeros
import all LegendreConjecture.OneSidedZeros
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! A compressed cutoff bound forces prime-side mass in a wider log-frequency window. -/

public section

namespace LegendreConjecture.OneSidedZeros

open MeasureTheory Real

/-- A uniform weighted lower bound on the compressed signal forces mass
from prime-side terms with log offsets of absolute value at most `H`. -/
theorem compressed_mass {η : ℝ → ℝ} {n : ℕ} {H : ℝ} (hη : ∀ x, 0 ≤ η x)
    (hH : 1 ≤ H)
    (hlow : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      weight t * (3 / 4 - primeSignal η n (t / H)) ≤ 1 / 100) :
    H / 2 ≤ ∑ m ∈ (primeTerms n).filter (fun m ↦ |logOffset n m| ≤ H),
      primeWeight η n m := by
  have hH0 : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hmass : (∫ t in (0 : ℝ)..2 * π, weight t) = 1 := by
    rw [integral_weight]
    simp [sin_two_pi, pi_ne_zero]
  have hsignal : Continuous (fun t : ℝ ↦ weight t * primeSignal η n (t / H)) :=
    continuous_weight.mul ((continuous_primeSignal η n).comp (continuous_id.div_const H))
  have hlower : 1 / 2 ≤ ∫ t in (0 : ℝ)..2 * π, weight t * primeSignal η n (t / H) := by
    have h := intervalIntegral.integral_mono_on (μ := volume)
      (show (0 : ℝ) ≤ 2 * π by positivity)
      (((continuous_weight.mul_const (3 / 4)).sub hsignal).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun t ht ↦ by
        simpa only [Pi.sub_apply, mul_sub] using hlow t ht)
    simp only [Pi.sub_apply] at h
    rw [intervalIntegral.integral_sub ((continuous_weight.mul_const (3 / 4)).intervalIntegrable _ _)
      (hsignal.intervalIntegrable _ _), intervalIntegral.integral_mul_const,
      hmass, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h
    linarith only [h, pi_lt_four]
  have hscale (u t : ℝ) : kernel u (t / H) = kernel (u / H) t / H := by
    unfold kernel
    rw [show t / H * u = t * (u / H) by ring]
    ring
  have htransform :
      (∫ t in (0 : ℝ)..2 * π, weight t * primeSignal η n (t / H)) =
        (∑ m ∈ primeTerms n, primeWeight η n m * fullKernel (logOffset n m / H)) / H := by
    simp only [primeSignal, Finset.mul_sum]
    rw [Finset.sum_div, intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro m _
      simp_rw [hscale, ← mul_div_assoc, mul_left_comm (weight _) (primeWeight η n m),
        intervalIntegral.integral_div, intervalIntegral.integral_const_mul, fullKernel]
    · intro m _
      exact (continuous_weight.mul (((continuous_kernel _).comp
        (continuous_id.div_const H)).const_mul _)).intervalIntegrable _ _
  rw [htransform] at hlower
  calc
    H / 2 = (1 / 2 : ℝ) * H := by ring
    _ ≤ ∑ m ∈ primeTerms n, primeWeight η n m * fullKernel (logOffset n m / H) :=
      (le_div_iff₀ hH0).mp hlower
    _ ≤ _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro m _
      have hp : 0 ≤ primeWeight η n m :=
        div_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (hη _)) (sqrt_nonneg _)
      split_ifs with hm
      · simpa only [mul_one] using mul_le_mul_of_nonneg_left (fullKernel_le_one _) hp
      · have houtside : 1 < |logOffset n m / H| := by
          rw [abs_div, abs_of_pos hH0, lt_div_iff₀ hH0, one_mul]
          exact lt_of_not_ge hm
        exact mul_nonpos_of_nonneg_of_nonpos hp (fullKernel_nonpos houtside)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.compressed_mass' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.compressed_mass
