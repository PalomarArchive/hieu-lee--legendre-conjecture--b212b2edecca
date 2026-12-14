module

public import LegendreConjecture.PairCorrelation
public import LegendreConjecture.PairWindowAutocorrelation
public import LegendreConjecture.PairRatioKernel

/-! The Gaussian triangle on the real axis equals the normalized window overlap. -/

public section

namespace LegendreConjecture.OneSidedZeros

open MeasureTheory Real Set

private theorem integral_gaussianTriangle_eq_interval {M : ℝ} (hM : 0 < M) (d : ℝ) :
    (∫ t : ℝ, max (1 - |t| / M) 0 * (exp (-(d - t) ^ 2) / √π)) =
      (∫ t in -M..M, (1 - |t| / M) * exp (-(d - t) ^ 2)) / √π := by
  simp_rw [← mul_div_assoc]
  rw [integral_div, intervalIntegral.integral_of_le ((neg_nonpos.mpr hM.le).trans hM.le),
    ← integral_Icc_eq_integral_Ioc]
  congr 1
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-M) M)]
  · apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp only [max_eq_left (sub_nonneg.mpr ((div_le_one hM).mpr (abs_le.mpr ht)))]
  · intro t ht
    have ht' : M ≤ |t| := le_of_lt (lt_of_not_ge fun h ↦ ht (abs_le.mp h))
    rw [max_eq_right (sub_nonpos.mpr ((one_le_div hM).mpr ht')), zero_mul]

/-- On the real axis the normalized Gaussian triangle is the window autocorrelation. -/
theorem ofReal_pairAutocorrelation_eq_pairGaussianTriangle {M : ℝ} (hM : 1 ≤ M) (d : ℝ) :
    (pairAutocorrelation M d : ℂ) = pairGaussianTriangle M (d : ℂ) := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  have hoverlap (r : ℝ) :
      (∫ x : ℝ, pairWindow M x * pairWindow M (x - r)) =
        ((∫ t in -M..M, (1 - |t| / M) * exp (-(r - t) ^ 2)) / √π) / M := by
    simpa only [sub_zero, integral_gaussianTriangle_eq_interval hM0] using
      integral_pairWindow_mul_sub hM 0 r
  have hzero : (∫ x : ℝ, pairWindow M x ^ 2) = (pairGaussianValue M / √π) / M := by
    simpa only [sub_zero, ← pow_two, zero_sub, neg_sq, pairGaussianValue] using hoverlap 0
  rw [pairAutocorrelation, hoverlap d, hzero, div_div_div_cancel_right₀ hM0.ne',
    div_div_div_cancel_right₀ (sqrt_pos.mpr pi_pos).ne']
  unfold pairGaussianTriangle
  simp only [← Complex.ofReal_sub, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, intervalIntegral.integral_ofReal,
    ← Complex.ofReal_div]

/-- The ordered pair sum with its kernel expressed as a Gaussian triangle. -/
theorem pairCorrelation_eq_pairGaussianTriangle_sum (n : ℕ) {H : ℝ}
    (hM : 1 ≤ pairWidth H) :
    pairCorrelation n H = ∑ z ∈ pairBand H, ∑ w ∈ pairBand H,
      zeroMass z * zeroMass w * cos ((z.im - w.im) * log (squareCenter n)) *
        (pairGaussianTriangle (pairWidth H) ((w.im - z.im : ℝ) : ℂ)).re := by
  rw [pairCorrelation_eq_pairSum n hM]
  simp_rw [← ofReal_pairAutocorrelation_eq_pairGaussianTriangle hM, Complex.ofReal_re]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.ofReal_pairAutocorrelation_eq_pairGaussianTriangle' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.ofReal_pairAutocorrelation_eq_pairGaussianTriangle

/-- info: 'LegendreConjecture.OneSidedZeros.pairCorrelation_eq_pairGaussianTriangle_sum' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.pairCorrelation_eq_pairGaussianTriangle_sum
