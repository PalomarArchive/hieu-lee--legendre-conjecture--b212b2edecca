module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Fourier inversion and absolute moments for the cosine density of a smooth cutoff. -/

public section

namespace LegendreConjecture.OneSidedZeros

open MeasureTheory Real
open scoped ContDiff FourierTransform SchwartzMap

private theorem integrable_cubic_weight (q : 𝓢(ℝ, ℝ)) :
    Integrable (fun s ↦ (1 + |s|) ^ 3 * |q s|) := by
  refine ((q.integrable.norm.add (q.integrable_pow_mul volume 3)).const_mul 4).mono'
    (by fun_prop) (ae_of_all _ fun s ↦ ?_)
  change ‖(1 + |s|) ^ 3 * |q s|‖ ≤ 4 * (‖q s‖ + ‖s‖ ^ 3 * ‖q s‖)
  rw [Real.norm_of_nonneg (by positivity)]
  simp only [Real.norm_eq_abs]
  calc
    _ ≤ (4 * (1 + |s| ^ 3)) * |q s| := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      have h := add_pow_le (a := (1 : ℝ)) (b := |s|) zero_le_one (abs_nonneg _) 3
      norm_num at h
      exact h
    _ = _ := by rw [mul_assoc, add_mul, one_mul]

/-- The cosine density of a smooth cutoff with value one at zero has mass one and an
integrable cubic absolute moment. -/
theorem cosine_density_moments {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x, 1 ≤ |x| → f x = 0) (h0 : f 0 = 1) :
    let φ := fun s : ℝ ↦ ∫ v in (-1 : ℝ)..1, f v * Real.cos (s * v) / (2 * Real.pi)
    Integrable φ ∧ (∫ s, φ s) = 1 ∧ Integrable (fun s ↦ (1 + |s|) ^ 3 * |φ s|) := by
  intro φ
  let c : ℝ := 2 * π
  have hc : 0 < c := mul_pos two_pos pi_pos
  have hzero (x : ℝ) (hx : x ∉ Set.Ioc (-1 : ℝ) 1) : f x = 0 := by
    apply hs x
    refine le_of_not_gt fun h ↦ ?_
    obtain ⟨hl, hu⟩ := abs_lt.mp h
    exact hx ⟨hl, hu.le⟩
  have hsupport : HasCompactSupport (fun x ↦ (f x : ℂ)) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx ↦ ?_
    rw [hzero x (fun h ↦ hx (Set.Ioc_subset_Icc_self h)), Complex.ofReal_zero]
  let F : 𝓢(ℝ, ℂ) := hsupport.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)
  let g : 𝓢(ℝ, ℝ) := (𝓕 F).postcompCLM Complex.reCLM
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c⁻¹ (inv_ne_zero hc.ne'))
  let q : 𝓢(ℝ, ℝ) := c⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e g
  have hq (s : ℝ) : q s = g (s / c) / c := by
    change c⁻¹ * g (s * c⁻¹) = _
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm]
  have hcos (s : ℝ) : g (s / c) = ∫ v, f v * Real.cos (s * v) := by
    change (𝓕 F (s / c)).re = _
    rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    let K (v : ℝ) := Complex.exp ((↑(-2 * π * v * (s / c)) : ℂ) * Complex.I) * F v
    change Complex.reCLM (∫ v, K v) = _
    have hK : Integrable K := by
      refine F.integrable.mono ((by fun_prop : Continuous K).aestronglyMeasurable) ?_
      refine ae_of_all _ fun v ↦ ?_
      dsimp only [K]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [← Complex.reCLM.integral_comp_comm hK]
    apply integral_congr_ae
    refine ae_of_all _ fun v ↦ ?_
    change ((Complex.exp ((↑(-2 * π * v * (s / c)) : ℂ) * Complex.I)) * (f v : ℂ)).re = _
    have hangle : -2 * π * v * (s / c) = -(s * v) := by
      dsimp [c]
      field_simp [pi_ne_zero]
    rw [hangle, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg, mul_comm]
  have hφ : φ = ⇑q := by
    funext s
    change (∫ v in (-1 : ℝ)..1, f v * Real.cos (s * v) / c) = q s
    rw [hq, intervalIntegral.integral_div, intervalIntegral.integral_of_le (by norm_num), hcos]
    congr 1
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv ↦ ?_
    rw [hzero v hv, zero_mul]
  rw [hφ]
  refine ⟨q.integrable, ?_, integrable_cubic_weight q⟩
  have hinv : (∫ s, 𝓕 F s) = F 0 := by
    have h := congrArg (fun H : 𝓢(ℝ, ℂ) ↦ H 0)
      (FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) F)
    simpa only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq, inner_zero_right,
      AddChar.map_zero_eq_one, one_smul] using h
  have hg : (∫ s, g s) = 1 := by
    change (∫ s, Complex.reCLM (𝓕 F s)) = 1
    rw [Complex.reCLM.integral_comp_comm (𝓕 F).integrable, hinv]
    exact h0
  simp_rw [hq]
  rw [integral_div, Measure.integral_comp_div, abs_of_pos hc, smul_eq_mul, hg, mul_one,
    div_self hc.ne']

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.cosine_density_moments' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.cosine_density_moments
