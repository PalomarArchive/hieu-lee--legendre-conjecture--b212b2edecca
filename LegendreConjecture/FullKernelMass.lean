module

public import LegendreConjecture.KernelContinuity
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Fourier inversion gives the total mass of the full kernel. -/

public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Real MeasureTheory Set intervalIntegral
open scoped FourierTransform

private theorem fullKernel_even (x : ℝ) : fullKernel (-x) = fullKernel x := by
  simp only [fullKernel, kernel, mul_neg, sinc_neg]

private theorem continuous_fullKernel : Continuous fullKernel :=
  (show LipschitzWith 100 fullKernel from
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [Real.dist_eq, NNReal.coe_ofNat] using fullKernel_lipschitz x y).continuous

private theorem norm_fullKernel_le_inv_sq {x : ℝ} (hx : 2 ≤ |x|) :
    ‖fullKernel x‖ ≤ 1 / x ^ 2 := by
  have hout : 1 < |x| := (by norm_num : (1 : ℝ) < 2).trans_le hx
  have hx4 : 4 ≤ x ^ 2 := by
    simpa only [sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hx 2
  have hπ : 1 ≤ π ^ 2 := by
    nlinarith only [pi_gt_three, sq_nonneg (π - 1)]
  have hfactor : 1 ≤ π ^ 2 * (x ^ 2 - 1) :=
    one_le_mul_of_one_le_of_one_le hπ (by linarith only [hx4])
  have hformula :
      fullKernel x = (1 - cos (2 * π * x)) / (2 * π ^ 2 * x ^ 2 * (1 - x ^ 2)) :=
    integral_oneSidedKernel_eq x hout
  rw [Real.norm_eq_abs, abs_of_nonpos (fullKernel_nonpos hout), hformula,
    show 1 - x ^ 2 = -(x ^ 2 - 1) by ring, mul_neg, div_neg, neg_neg,
    show 2 * π ^ 2 * x ^ 2 * (x ^ 2 - 1) = (2 * (π ^ 2 * (x ^ 2 - 1))) * x ^ 2 by ring]
  have hx2 : 0 < x ^ 2 := by linarith only [hx4]
  have hxsub : 0 < x ^ 2 - 1 := by linarith only [hx4]
  apply (div_le_div_iff₀ (by positivity) hx2).2
  rw [one_mul]
  exact mul_le_mul_of_nonneg_right
    (show 1 - cos (2 * π * x) ≤ 2 * (π ^ 2 * (x ^ 2 - 1)) by
      linarith only [neg_one_le_cos (2 * π * x), hfactor]) hx2.le

/-- The full kernel is absolutely integrable. -/
theorem fullKernel_integrable : Integrable fullKernel := by
  have hmajor : IntegrableOn (fun x : ℝ ↦ x ^ (-2 : ℝ)) (Ioi 2) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_two
  have hr : IntegrableOn fullKernel (Ioi 2) := by
    refine hmajor.mono' continuous_fullKernel.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change (2 : ℝ) < x at hx
    have hx0 : 0 ≤ x := zero_le_two.trans hx.le
    simpa only [rpow_neg hx0, rpow_ofNat, one_div] using
      norm_fullKernel_le_inv_sq (x := x) (by simpa only [abs_of_nonneg hx0] using hx.le)
  have hl : IntegrableOn fullKernel (Iio (-2)) := by
    have hn := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).2 hr
    have hs : (fun x : ℝ ↦ -x) ⁻¹' Ioi 2 = Iio (-2) := by
      ext x
      change (2 : ℝ) < -x ↔ x < -2
      constructor <;> intro hx <;> linarith only [hx]
    change IntegrableOn (fun x ↦ fullKernel (-x)) ((fun x : ℝ ↦ -x) ⁻¹' Ioi 2) at hn
    simpa only [hs, fullKernel_even] using hn
  have hm : IntegrableOn fullKernel (Icc (-2) 2) :=
    continuous_fullKernel.continuousOn.integrableOn_compact isCompact_Icc
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (2 : ℝ)),
    ← Iio_union_Icc_eq_Iic (by norm_num : (-2 : ℝ) ≤ 2)]
  exact (hl.union hm).union hr

private def taper (t : ℝ) : ℝ := 1 - t / (2 * π) + sin t / (2 * π)

private theorem taper_end : taper (2 * π) = 0 := by
  simp [taper, two_pi_pos.ne']

private def fullKernelWindow (s : ℝ) : ℂ := (taper (2 * π * min |s| 1) : ℝ)

private theorem continuous_taper : Continuous taper := by
  unfold taper
  fun_prop

private theorem continuous_fullKernelWindow : Continuous fullKernelWindow := by
  unfold fullKernelWindow
  exact Complex.continuous_ofReal.comp (continuous_taper.comp (by fun_prop))

private theorem fullKernelWindow_of_one_le {s : ℝ} (hs : 1 ≤ |s|) :
    fullKernelWindow s = 0 := by
  simp [fullKernelWindow, min_eq_right hs, taper_end]

private theorem integral_taper_cos (x : ℝ) :
    (∫ t in (0 : ℝ)..2 * π, taper t * (cos (t * x) / π)) = fullKernel x := by
  have ht (t : ℝ) : HasDerivAt taper (-weight t) t := by
    have h₁ := (hasDerivAt_id t).div_const (2 * π)
    have h₂ := (hasDerivAt_sin t).div_const (2 * π)
    have h : HasDerivAt taper (0 - 1 / (2 * π) + cos t / (2 * π)) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub h₁).add h₂
    rwa [show 0 - 1 / (2 * π) + cos t / (2 * π) = -weight t by unfold weight; ring] at h
  have hk (t : ℝ) : HasDerivAt (kernel x) (cos (t * x) / π) t := by
    by_cases hx : x = 0
    · subst x
      rw [show kernel 0 = (fun s : ℝ ↦ s / π) by funext s; simp [kernel], mul_zero, cos_zero]
      exact (hasDerivAt_id t).div_const π
    have hd : HasDerivAt (fun s : ℝ ↦ s * x) x t := by
      simpa only [id, one_mul] using (hasDerivAt_id t).mul_const x
    have h : HasDerivAt (kernel x) (cos (t * x) * x / (π * x)) t := by
      rw [show kernel x = (fun s : ℝ ↦ sin (s * x) / (π * x)) from
        funext (kernel_eq_sin_div hx)]
      exact ((hasDerivAt_sin (t * x)).comp t hd).div_const (π * x)
    rwa [show cos (t * x) * x / (π * x) = cos (t * x) / π by field_simp] at h
  have hcos : Continuous (fun t : ℝ ↦ cos (t * x) / π) := by fun_prop
  have hw : Continuous weight := by unfold weight; fun_prop
  rw [integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    continuous_taper.continuousOn (continuous_iff_continuousAt.2
      (fun t ↦ (hk t).continuousAt)).continuousOn
    (fun t _ ↦ ht t) (fun t _ ↦ hk t) (hw.neg.intervalIntegrable _ _)
    (hcos.intervalIntegrable _ _)]
  simp only [taper_end, kernel, zero_div, zero_mul, mul_zero, sub_self, zero_sub,
    neg_mul, intervalIntegral.integral_neg, neg_neg]
  rfl

private theorem fourier_fullKernelWindow (x : ℝ) :
    𝓕 fullKernelWindow x = (fullKernel x : ℂ) := by
  let F : ℝ → ℂ := fun s ↦ Complex.exp ((↑(-2 * π * s * x) : ℂ) * Complex.I) *
    fullKernelWindow s
  have hc : Continuous F := by
    unfold F
    exact (show Continuous (fun s : ℝ ↦
      Complex.exp ((↑(-2 * π * s * x) : ℂ) * Complex.I)) by fun_prop).mul
      continuous_fullKernelWindow
  have hs (s : ℝ) (h : s ∉ Icc (-1 : ℝ) 1) : F s = 0 := by
    have ha : 1 ≤ |s| := le_of_lt (lt_of_not_ge fun h' ↦ h (abs_le.mp h'))
    simp [F, fullKernelWindow_of_one_le ha]
  rw [fourier_real_eq_integral_exp_smul]
  change (∫ s, F s) = (fullKernel x : ℂ)
  calc
    (∫ s, F s) = ∫ s in (-1 : ℝ)..1, F s := by
      rw [integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
      congr 1
      refine (indicator_eq_self.2 ?_).symm
      intro s h
      exact by_contra fun hn ↦ h (hs s hn)
    _ = ∫ s in (0 : ℝ)..1, (F (-s) + F s) := by
      rw [← integral_add_adjacent_intervals (b := (0 : ℝ))
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),
        intervalIntegral.integral_add (f := fun s ↦ F (-s))
          ((hc.comp continuous_neg).intervalIntegrable _ _)
          (hc.intervalIntegrable _ _), integral_comp_neg, neg_zero]
    _ = (↑(∫ s in (0 : ℝ)..1, 2 * taper (2 * π * s) * cos (2 * π * s * x)) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le zero_le_one]
      intro s hs
      simp only [F, fullKernelWindow, abs_neg, abs_of_nonneg hs.1, min_eq_left hs.2]
      rw [show -2 * π * -s * x = 2 * π * s * x by ring,
        show -2 * π * s * x = -(2 * π * s * x) by ring,
        Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
      simp only [cos_neg, sin_neg, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    _ = _ := by
      congr 1
      rw [← integral_taper_cos]
      let g : ℝ → ℝ := fun t ↦ taper t * (cos (t * x) / π)
      change (∫ s in (0 : ℝ)..1, 2 * taper (2 * π * s) * cos (2 * π * s * x)) =
        ∫ t in (0 : ℝ)..2 * π, g t
      calc
        _ = ∫ s in (0 : ℝ)..1, (2 * π) * g ((2 * π) * s) := by
          apply intervalIntegral.integral_congr
          intro s _
          dsimp [g]
          field_simp
        _ = _ := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_comp_mul_left g two_pi_pos.ne', mul_zero, mul_one,
            smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ two_pi_pos.ne', one_mul]

/-- The signed mass on the whole real line is one. -/
theorem integral_fullKernel : (∫ x, fullKernel x) = 1 := by
  have hw : Integrable fullKernelWindow :=
    continuous_fullKernelWindow.integrable_of_hasCompactSupport
      (HasCompactSupport.intro isCompact_Icc fun x hx ↦
        fullKernelWindow_of_one_le (le_of_lt (lt_of_not_ge fun h ↦ hx (abs_le.mp h))))
  have hf : Integrable (𝓕 fullKernelWindow) := by
    rw [show 𝓕 fullKernelWindow = (fun x ↦ (fullKernel x : ℂ)) from
      funext fourier_fullKernelWindow]
    exact fullKernel_integrable.ofReal
  have h := hw.fourierInv_fourier_eq hf (v := (0 : ℝ)) continuous_fullKernelWindow.continuousAt
  rw [fourierInv_eq_fourier_neg, neg_zero, fourier_real_eq_integral_exp_smul] at h
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul,
    fourier_fullKernelWindow, integral_complex_ofReal, fullKernelWindow,
    abs_zero, min_eq_left zero_le_one, taper, zero_div, sin_zero, sub_zero, add_zero,
    Complex.ofReal_one] at h
  exact_mod_cast h

/-- The exterior negative mass is twice the central half-interval integral minus one. -/
theorem fullKernel_exterior_eq :
    (∫ x : ℝ in {x : ℝ | 1 < |x|}, max (-fullKernel x) 0) =
      2 * (∫ x in (0 : ℝ)..1, fullKernel x) - 1 := by
  have he : {x : ℝ | 1 < |x|} = (Icc (-1 : ℝ) 1)ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, mem_Icc, ← abs_le, not_le]
  have hneg : (∫ x : ℝ in {x : ℝ | 1 < |x|}, max (-fullKernel x) 0) =
      -(∫ x : ℝ in {x : ℝ | 1 < |x|}, fullKernel x) := by
    rw [← MeasureTheory.integral_neg]
    apply setIntegral_congr_fun (measurableSet_lt measurable_const continuous_abs.measurable)
    intro x hx
    exact max_eq_left (neg_nonneg.mpr (fullKernel_nonpos hx))
  have hcent : (∫ x in (0 : ℝ)..1, fullKernel x) =
      ∫ x in (-1 : ℝ)..0, fullKernel x := by
    calc
      _ = ∫ x in (0 : ℝ)..1, fullKernel (-x) := by simp only [fullKernel_even]
      _ = _ := by rw [integral_comp_neg, neg_zero]
  have hsplit := integral_add_adjacent_intervals
    (a := (-1 : ℝ)) (b := 0) (c := 1) (μ := volume)
    (continuous_fullKernel.intervalIntegrable _ _) (continuous_fullKernel.intervalIntegrable _ _)
  rw [← hcent, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc] at hsplit
  have htotal := integral_add_compl measurableSet_Icc fullKernel_integrable
    (s := Icc (-1 : ℝ) 1)
  rw [integral_fullKernel] at htotal
  rw [hneg, he]
  linarith only [hsplit, htotal]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.integral_fullKernel' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.integral_fullKernel

/-- info: 'LegendreConjecture.OneSidedZeros.fullKernel_exterior_eq' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.fullKernel_exterior_eq
