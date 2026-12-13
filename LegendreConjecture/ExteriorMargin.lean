module

public import LegendreConjecture.BroadMass
import LegendreConjecture.ExteriorPenalty
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For every large anchor, the exterior loss is larger than both the
proper-power contribution and the error in sharpening the explicit formula. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Finset Real

private theorem negligible_cost {A c : ℝ} (ha : 0 < A) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, properPowerBound n + 2 * π * (A * log n / n) ≤ c / (log n)^3 := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hpow := (isLittleO_log_rpow_rpow_atTop (3 : ℕ) hhalf).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop)
  filter_upwards [(squarePrimePowerBudget_isLittleO_rpow hhalf).def
    (show 0 < c / 2 by positivity), hpow.def zero_lt_one,
    eventually_log_power_le 4 (show 0 < 4 * π * A / c by positivity),
    eventually_ge_atTop (2 : ℕ)] with n hb hp he hn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hl := log_pos hn1
  have hroot : 0 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by positivity
  rw [norm_eq_abs, norm_of_nonneg hroot] at hb
  simp only [Function.comp_apply, norm_eq_abs, rpow_natCast, abs_of_nonneg hroot,
    abs_of_pos (pow_pos hl 3), one_mul] at hp
  have hm := mul_le_mul ((le_abs_self _).trans hb) hp (pow_nonneg hl.le 3) (by positivity)
  rw [mul_assoc, ← sq, ← sqrt_eq_rpow, sq_sqrt hn0.le] at hm
  unfold properPowerBound
  field_simp at he ⊢
  linarith only [hm,he]

private theorem exterior_gain (rh : RiemannHypothesis) {η : ℝ → ℝ} (hη : SmoothBump η) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      (∑ m ∈ primeTerms n, primeWeight η n m * fullKernel (logOffset n m)) +
        2 * c / (log n)^3 ≤ interiorKernelSum η n := by
  obtain ⟨D,hD,h⟩ := broad_mass rh hη
  refine ⟨1 / (2 * 1000000000000000 * D^3), by positivity, ?_⟩
  filter_upwards [h, eventually_frequency_mass, eventually_ge_atTop (1000000000000 : ℕ)]
    with n hmass hbin hn
  have hn' : (1000000000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hb := hbin η hη.le_one hη.support (primeTerms n) (fun _ hm ↦ (mem_Icc.mp hm).1)
  have hu := hb 1 le_rfl (by linarith)
  simp only [div_one] at hu
  have he := exterior_penalty (primeTerms n) (primeWeight η n) (logOffset n) hmass.1
    (fun m _ ↦ hη.toBumpBounds.weight_nonneg n m)
    (hb 1000000 (by norm_num) (by norm_num; linarith)) hu hmass.2
  have hl : 0 < log n := log_pos (by linarith : (1 : ℝ) < n)
  rw [show 2 * (1 / (2 * 1000000000000000 * D ^ 3)) / (log n)^3 =
    1 / (1000000000000000 * (D * log n)^3) by field_simp]
  exact he

/-- The error bound is two-sided when all the arithmetic terms are retained. -/
theorem kernel_sum_error (rh : RiemannHypothesis) {η : ℝ → ℝ} (hη : SmoothBump η) :
    ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 4 ≤ n →
      |1 - (∑ m ∈ primeTerms n, primeWeight η n m * fullKernel (logOffset n m)) -
        2 * cutoffAverage n| ≤ 2 * π * (A * log n / n) := by
  obtain ⟨A,ha,herr⟩ := window_sharp_smooth_error hη
  refine ⟨A,ha,fun n hn ↦ ?_⟩
  have hf := localExplicitFormula_of_rh rh hη hn
  rw [← (integrated_discrepancy η n).2, ← Real.norm_eq_abs]
  have hπ : 0 ≤ 2 * π := by positivity
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 2 * π) (C := A * log n / n)
    (f := fun t ↦ weight t * (1 - primeSignal η n t - 2 * zeroSignal n t)) (by
      intro t ht
      rw [Set.uIoc_of_le hπ] at ht
      replace ht := Set.Ioc_subset_Icc_self ht
      obtain ⟨hw,hw1,hw2⟩ := weight_bounds ht.1
      have h := herr n hn t ht _ hw hw1 hw2
      rw [smoothResidual_eq_zero hη hf ht, sub_zero, sharpResidual_eq η n ht.2] at h
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
      exact h)
  simpa only [sub_zero, abs_of_nonneg hπ, mul_comm (2 * π)] using hb

/-- The total prime mass must compensate for the negative exterior even when
the signed zero average reaches or slightly exceeds one half. -/
theorem exterior_margin (rh : RiemannHypothesis) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      1 + c / (log n)^3 ≤
        2 * cutoffAverage n + (∑ p ∈ primesBetweenSquares n, log p) / n := by
  obtain ⟨η,hη⟩ := exists_smoothBump
  obtain ⟨c,hc,hgain⟩ := exterior_gain rh hη
  obtain ⟨A,ha,herr⟩ := kernel_sum_error rh hη
  refine ⟨c,hc,?_⟩
  filter_upwards [hgain, negligible_cost ha hc, eventually_ge_atTop (4 : ℕ)] with n hg he hn
  have hl := (abs_le.mp (herr n hn)).2
  have hi : interiorKernelSum η n ≤ properPowerBound n +
      (∑ p ∈ primesBetweenSquares n, log p) / n :=
    interior_sum_le_prime_mass hη.nonneg hη.le_one (by omega)
      (sum_vonMangoldt_nonprime_between_squares_le n)
  rw [mul_div_assoc] at hg
  linarith only [hi,hl,hg,he]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.exterior_margin' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.exterior_margin
