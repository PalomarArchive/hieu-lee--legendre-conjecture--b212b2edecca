module

public import LegendreConjecture.IntegerReconstruction
import LegendreConjecture.SchwartzDensity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Smooth localization of the integer-sampling kernel on the critical line. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open MeasureTheory Real
open scoped ContDiff FourierTransform SchwartzMap

private theorem real_integral_odd {f : ℝ → ℝ} (h : f.Odd) : (∫ x, f x) = 0 := by
  have hs : (∫ x, f (-x)) = ∫ x, f x := by
    simpa using Measure.integral_comp_mul_left f (-1)
  rw [show (fun x ↦ f (-x)) = fun x ↦ -f x from funext h, integral_neg] at hs
  linarith only [hs]

private theorem integrable_as_exp_mul {f : ℝ → ℂ} (hf : Integrable f) (r : ℝ) :
    Integrable (fun x : ℝ ↦ Complex.exp (↑(r * x) * Complex.I) * f x) := by
  refine hf.mono ((by fun_prop : Continuous
    (fun x : ℝ ↦ Complex.exp (↑(r * x) * Complex.I))).aestronglyMeasurable.mul
      hf.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
  change ‖Complex.exp (↑(r * x) * Complex.I) * f x‖ ≤ ‖f x‖
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem complex_integral_re {f : ℝ → ℂ} (hf : Integrable f) :
    (∫ x, f x).re = ∫ x, (f x).re := (integral_re hf).symm

private theorem complex_integral_im {f : ℝ → ℂ} (hf : Integrable f) :
    (∫ x, f x).im = ∫ x, (f x).im := (integral_im hf).symm

private theorem fourier_of_real_re {f : ℝ → ℝ}
    (hf : Integrable (fun x ↦ (f x : ℂ))) (r : ℝ) :
    (𝓕 (fun x ↦ (f x : ℂ)) (-(r / (2 * π)))).re = ∫ x, f x * cos (r * x) := by
  rw [fourier_real_eq_integral_exp_smul]
  simp_rw [show ∀ x : ℝ, -2 * π * x * -(r / (2 * π)) = r * x by
    intro x
    field_simp [pi_ne_zero], smul_eq_mul]
  rw [complex_integral_re (integrable_as_exp_mul hf r)]
  apply integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_comm _ _

private theorem fourier_of_real_im {f : ℝ → ℝ} (he : f.Even)
    (hf : Integrable (fun x ↦ (f x : ℂ))) (w : ℝ) :
    (𝓕 (fun x ↦ (f x : ℂ)) w).im = 0 := by
  rw [fourier_real_eq_integral_exp_smul]
  let r := -2 * π * w
  simp_rw [show ∀ x : ℝ, -2 * π * x * w = r * x by intro x; dsimp [r]; ring, smul_eq_mul]
  rw [complex_integral_im (integrable_as_exp_mul hf r)]
  refine real_integral_odd fun x ↦ ?_
  simp only [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
    Complex.exp_ofReal_mul_I_im, mul_neg, sin_neg, he x, neg_mul]

/-- A smooth even cutoff is the cosine integral of its own angular Fourier density. -/
private theorem cosineDensity_inversion {η : ℝ → ℝ} (hη : SmoothBump η) (x : ℝ) :
    η x = ∫ s, cosineDensity η s * cos (s * x) := by
  let c := 2 * π
  have hc : 0 < c := by dsimp [c]; positivity
  have hzero (v : ℝ) (hv : v ∉ Set.Ioc (-1 : ℝ) 1) : η v = 0 :=
    hη.support v (le_of_not_gt fun h ↦ hv ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩)
  have hs : HasCompactSupport (fun v ↦ (η v : ℂ)) :=
    HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1))
      fun v hv ↦ by rw [hzero v (fun h ↦ hv (Set.Ioc_subset_Icc_self h)), Complex.ofReal_zero]
  let F : 𝓢(ℝ, ℂ) := hs.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hη.smooth)
  have hF (v : ℝ) : F v = (η v : ℂ) := rfl
  have hi : Integrable (fun v ↦ (η v : ℂ)) := F.integrable
  have hφ (s : ℝ) : cosineDensity η s = (𝓕 F (-(s / c))).re / c := by
    rw [cosineDensity, intervalIntegral.integral_div, intervalIntegral.integral_of_le (by norm_num),
      SchwartzMap.fourier_coe]
    change _ = (𝓕 (fun v ↦ (η v : ℂ)) (-(s / (2 * π)))).re / c
    rw [fourier_of_real_re hi]
    congr 1
    exact setIntegral_eq_integral_of_forall_compl_eq_zero (fun v hv ↦ by simp [hzero v hv])
  have hreal (s : ℝ) : (𝓕 F s).im = 0 := by
    rw [SchwartzMap.fourier_coe]
    exact fourier_of_real_im hη.even hi s
  have hscale : (∫ s, cosineDensity η s * cos (s * x)) =
      ∫ s, (𝓕 F s).re * cos (c * s * x) := by
    let g (s : ℝ) := (𝓕 F s).re * cos (c * s * x)
    calc
      _ = (∫ s, g (s / (-c))) / c := by
        rw [← integral_div]
        apply integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        rw [hφ]
        have hangle : c * (s / (-c)) * x = -(s * x) := by field_simp [hc.ne']
        rw [show s / (-c) = -(s / c) by ring]
        have ht : c * (-(s / c)) * x = -(s * x) := by
          rwa [← div_neg]
        rw [show g (-(s / c)) = (𝓕 F (-(s / c))).re * cos (s * x) by
          dsimp only [g]
          rw [ht, cos_neg]]
        ring
      _ = _ := by
        rw [Measure.integral_comp_div, abs_neg, abs_of_pos hc, smul_eq_mul,
          mul_div_cancel_left₀ _ hc.ne']
  rw [hscale]
  have hinv := congrArg (fun H : 𝓢(ℝ, ℂ) ↦ H x)
    (FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) F)
  have hv : (∫ s : ℝ, Complex.exp (↑((c * x) * s) * Complex.I) * 𝓕 F s) = (η x : ℂ) := by
    rw [← hF x]
    change ((𝓕⁻ (𝓕 F) : 𝓢(ℝ, ℂ)) x) = F x at hinv
    simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq'] at hinv
    change (∫ s : ℝ, Complex.exp (↑(2 * π * inner ℝ s x) * Complex.I) * 𝓕 F s) = F x
      at hinv
    refine (integral_congr_ae (ae_of_all _ fun s ↦ ?_)).trans hinv
    rw [show c * x * s = 2 * π * inner ℝ s x by simp only [c, Real.inner_apply]; ring]
  have h := congrArg Complex.re hv
  rw [complex_integral_re (integrable_as_exp_mul (𝓕 F).integrable (c * x)), Complex.ofReal_re] at h
  refine h.symm.trans (integral_congr_ae (ae_of_all _ fun s ↦ ?_))
  dsimp only
  rw [Complex.mul_re, hreal, mul_zero, sub_zero, Complex.exp_ofReal_mul_I_re]
  rw [show c * x * s = c * s * x by ring, mul_comm]

private theorem integrable_mul_cos {f : ℝ → ℝ} (hf : Integrable f) (r : ℝ) :
    Integrable (fun x ↦ f x * cos (r * x)) :=
  hf.mono (hf.aestronglyMeasurable.mul
    (by fun_prop : Continuous (fun x ↦ cos (r * x))).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))

/-- The cubic absolute density moment also controls the quadratic error at the cutoff center. -/
private theorem cosineDensity_center_error {η : ℝ → ℝ} (hη : SmoothBump η) (x : ℝ) :
    |η x - 1| ≤ (∫ s, (1 + |s|)^3 * |cosineDensity η s|) * x^2 := by
  let φ := cosineDensity η
  obtain ⟨hi, hm, hM⟩ := cosine_density_moments hη.smooth hη.support hη.center
  change Integrable φ at hi
  change (∫ s, φ s) = 1 at hm
  change Integrable (fun s ↦ (1 + |s|)^3 * |φ s|) at hM
  have he : η x - 1 = (∫ s, φ s * cos (s * x)) - ∫ s, φ s := by
    rw [hm, ← cosineDensity_inversion hη x]
  rw [he]
  simp_rw [mul_comm _ x]
  rw [← integral_sub (integrable_mul_cos hi x) hi, ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  rw [← integral_mul_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
    (hM.mul_const _) (ae_of_all _ fun s ↦ ?_)
  dsimp only
  rw [← mul_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
  have hcos : -(cos (x * s) - 1) ≤ x ^ 2 * |s| ^ 2 := by
    rw [sq_abs, ← mul_pow]
    linarith [one_sub_sq_div_two_le_cos (x := x * s), sq_nonneg (x * s)]
  have hs : |s| ^ 2 ≤ (1 + |s|)^3 := by
    calc
      _ ≤ (1 + |s|)^2 := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
      _ ≤ _ := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (abs_nonneg s))
  calc
    _ ≤ |φ s| * (x^2 * |s|^2) := mul_le_mul_of_nonneg_left hcos (abs_nonneg _)
    _ = |s|^2 * (|φ s| * x^2) := by ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hs (by positivity)

private theorem localized_cosine_eq {η K : ℝ → ℝ} (hη : SmoothBump η)
    (hK : Integrable K) (m y : ℝ) :
    (∫ v, η (v / m) * K v * cos (y * v)) =
      ∫ s, cosineDensity η s *
        (((∫ v, K v * cos ((y + s / m) * v)) +
          ∫ v, K v * cos ((y - s / m) * v)) / 2) := by
  let φ := cosineDensity η
  obtain ⟨hφ, _, _⟩ := cosine_density_moments hη.smooth hη.support hη.center
  change Integrable φ at hφ
  let F (v s : ℝ) := (K v * φ s) * cos ((s / m) * v) * cos (y * v)
  have hprod : Integrable (fun p : ℝ × ℝ ↦ K p.1 * φ p.2) (volume.prod volume) :=
    hK.mul_prod hφ
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    apply hprod.mono
    · have hc : Continuous (fun p : ℝ × ℝ ↦ cos ((p.2 / m) * p.1)) := by fun_prop
      have hd : Continuous (fun p : ℝ × ℝ ↦ cos (y * p.1)) := by fun_prop
      exact (hprod.aestronglyMeasurable.mul hc.aestronglyMeasurable).mul hd.aestronglyMeasurable
    · refine ae_of_all _ fun p ↦ ?_
      simp only [Function.uncurry, F, Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)).trans
        (mul_le_of_le_one_right (by positivity) (abs_cos_le_one _))
  calc
    _ = ∫ v, ∫ s, F v s := by
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only
      rw [cosineDensity_inversion hη (v / m)]
      rw [← integral_mul_const, ← integral_mul_const]
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      dsimp only
      rw [show s * (v / m) = s / m * v by ring]
      dsimp [F, φ]
      ring
    _ = ∫ s, ∫ v, F v s := integral_integral_swap hF
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      dsimp only
      rw [← integral_add (integrable_mul_cos hK _) (integrable_mul_cos hK _),
        ← integral_div, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only
      rw [add_mul, sub_mul, cos_add, cos_sub]
      dsimp [F, φ]
      ring

private theorem samplingKernel_real_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (samplingKernel a) := by
  simpa only [Complex.reCLM_apply, Complex.ofReal_re] using
    Complex.reCLM.integrable_comp (samplingKernel_integrable ha)

private theorem samplingKernel_second_moment {a : ℝ} (ha : 0 < a) :
    Integrable (fun v ↦ v^2 * |samplingKernel a v|) := by
  refine (integrable_inv_one_add_sq.const_mul (2 * (1 + 1 / a^4))).mono'
    (by
      have := (samplingKernel_smooth a).continuous
      fun_prop) (ae_of_all _ fun v ↦ ?_)
  change ‖v^2 * |samplingKernel a v|‖ ≤ 2 * (1 + 1 / a^4) * (1 + v^2)⁻¹
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  by_cases h : |v| ≤ 1
  · have hv : v^2 ≤ 1 := by rw [← sq_abs v]; exact pow_le_one₀ (abs_nonneg _) h
    calc
      _ ≤ (1 * 1) * 2 := mul_le_mul
        (mul_le_mul hv (abs_samplingKernel_le_one _ _) (abs_nonneg _) zero_le_one)
        (by linarith) (by positivity) (by positivity)
      _ ≤ _ := by
        have hC : 0 ≤ (1 : ℝ) / a^4 := by positivity
        linarith
  · have hv : 1 < |v| := lt_of_not_ge h
    have hv₀ := abs_pos.mp (zero_lt_one.trans hv)
    have hsq : 1 ≤ v^2 := by rw [← sq_abs v]; exact one_le_pow₀ hv.le
    have hsinc : |sinc (a * v)| ≤ 1 / (a * |v|) := by
      rw [sinc_of_ne_zero (mul_ne_zero ha.ne' hv₀), abs_div, abs_mul, abs_of_pos ha]
      exact div_le_div_of_nonneg_right (abs_sin_le_one _) (by positivity)
    have hkernel : |samplingKernel a v| ≤ (1 / (a * |v|))^4 := by
      rw [samplingKernel, abs_mul, abs_pow, ← one_mul ((1 / (a * |v|)) ^ 4)]
      exact mul_le_mul (abs_sinc_le_one _) (pow_le_pow_left₀ (abs_nonneg _) hsinc 4)
        (by positivity) zero_le_one
    calc
      _ ≤ (v^2 * (1 / (a * |v|))^4) * (2 * v^2) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hkernel (sq_nonneg _))
          (by linarith) (by positivity) (by positivity)
      _ = 2 / a^4 := by
        rw [← sq_abs v]
        field_simp [ha.ne', abs_ne_zero.mpr hv₀]
      _ ≤ _ := by rw [← mul_one_div]; linarith

private theorem samplingWeight_cosine {a : ℝ} (ha : 0 < a) (y : ℝ) :
    samplingWeight a y = ∫ v, samplingKernel a v * cos (y * v) :=
  fourier_of_real_re (samplingKernel_integrable ha) y

private theorem abs_samplingWeight_le {a : ℝ} (ha : 0 < a) (y : ℝ) :
    |samplingWeight a y| ≤ ∫ v, |samplingKernel a v| := by
  rw [samplingWeight_cosine ha, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
  · exact (samplingKernel_real_integrable ha).abs
  · refine ae_of_all _ fun v ↦ ?_
    dsimp only
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

private theorem sampling_cutoff_integrable {η : ℝ → ℝ} (hη : SmoothBump η)
    {a : ℝ} (ha : 0 < a) (m : ℝ) :
    Integrable (fun v ↦ η (v / m) * samplingKernel a v) := by
  have hc := hη.smooth.continuous
  have hK := (samplingKernel_smooth a).continuous
  refine (samplingKernel_real_integrable ha).mono (by fun_prop) (ae_of_all _ fun v ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hη.nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (hη.le_one _)

private theorem localized_cosine_near {η : ℝ → ℝ} (hη : SmoothBump η) {a m y : ℝ}
    (ha : 0 < a) :
    |(∫ v, η (v / m) * samplingKernel a v * cos (y * v)) - samplingWeight a y| ≤
      (∫ s, (1 + |s|)^3 * |cosineDensity η s|) *
        (∫ v, v^2 * |samplingKernel a v|) / m^2 := by
  let M := ∫ s, (1 + |s|)^3 * |cosineDensity η s|
  let K := samplingKernel a
  rw [samplingWeight_cosine ha, ← integral_sub
    (integrable_mul_cos (sampling_cutoff_integrable hη ha m) y)
    (integrable_mul_cos (samplingKernel_real_integrable ha) y), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  change _ ≤ M * (∫ v, v^2 * |K v|) / m^2
  rw [mul_div_assoc, ← integral_div, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
    (((samplingKernel_second_moment ha).div_const _).const_mul _) (ae_of_all _ fun v ↦ ?_)
  dsimp only
  rw [show η (v / m) * K v * cos (y * v) - K v * cos (y * v) =
    (η (v / m) - 1) * K v * cos (y * v) by ring,
    Real.norm_eq_abs, abs_mul, abs_mul]
  calc
    _ ≤ |η (v / m) - 1| * |K v| :=
      mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
    _ ≤ M * (v / m)^2 * |K v| :=
      mul_le_mul_of_nonneg_right (cosineDensity_center_error hη _) (abs_nonneg _)
    _ = _ := by rw [div_pow]; ring

private theorem localized_cosine_far {η : ℝ → ℝ} (hη : SmoothBump η) {a m t : ℝ}
    (ha : 0 < a) (hm : 1 ≤ m) (ht : 2 * (π + 4 * a) * m < t) :
    |∫ v, η (v / m) * samplingKernel a v * cos (t / m * v)| ≤
      64 * (∫ v, |samplingKernel a v|) *
        (∫ s, (1 + |s|)^3 * |cosineDensity η s|) / (m^2 * (1 + t / m)^3) := by
  let R := π + 4 * a
  let J := ∫ v, |samplingKernel a v|
  let φ := cosineDensity η
  let f (s : ℝ) := (samplingWeight a (t / m + s / m) + samplingWeight a (t / m - s / m)) / 2
  have hR : 1 ≤ R := by dsimp [R]; linarith [Real.pi_gt_three]
  have hm₀ : 0 < m := by linarith
  have htr : 2 * R < t / m := (lt_div_iff₀ hm₀).mpr ht
  have ht₀ : 0 < t / m := by linarith
  have htpos : 0 < t := (mul_pos (mul_pos two_pos (zero_lt_one.trans_le hR)) hm₀).trans ht
  have hD : 0 < m^2 * (1 + t / m)^3 := by positivity
  obtain ⟨_, _, hM⟩ := cosine_density_moments hη.smooth hη.support hη.center
  rw [localized_cosine_eq hη (samplingKernel_real_integrable ha)]
  simp_rw [← samplingWeight_cosine ha]
  change |∫ s, φ s * f s| ≤ 64 * J * (∫ s, (1 + |s|)^3 * |φ s|) / _
  rw [← Real.norm_eq_abs, mul_div_assoc, ← integral_div, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (ae_of_all _ fun _ ↦ norm_nonneg _) ((hM.div_const _).const_mul _) (ae_of_all _ fun s ↦ ?_))
  dsimp only
  by_cases hs : t / 2 ≤ |s|
  · have hle : |f s| ≤ J := by
      dsimp only [f]
      have htwo : (0 : ℝ) < 2 := two_pos
      rw [abs_div, abs_of_pos htwo, div_le_iff₀ htwo]
      exact (abs_add_le _ _).trans (by
        linarith [abs_samplingWeight_le ha (t / m + s / m),
          abs_samplingWeight_le ha (t / m - s / m)])
    have hdenom : m^2 * (1 + t / m)^3 ≤ 64 * (1 + |s|)^3 := by
      have hm' : m^2 ≤ m^3 := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hm
      have ht' : 1 + t / m ≤ 2 * (t / m) := by linarith
      calc
        _ ≤ m^3 * (2 * (t / m))^3 :=
          mul_le_mul hm' (pow_le_pow_left₀ (by positivity) ht' 3) (by positivity) (by positivity)
        _ = (2 * t)^3 := by field_simp
        _ ≤ (4 * (1 + |s|))^3 := by
          apply pow_le_pow_left₀ (by positivity) (by linarith) 3
        _ = _ := by ring
    rw [Real.norm_eq_abs, abs_mul, show 64 * J * ((1 + |s|)^3 * |φ s| / (m^2 * (1 + t / m)^3)) =
      (|φ s| * J) * ((64 * (1 + |s|)^3) / (m^2 * (1 + t / m)^3)) by ring]
    exact (mul_le_mul_of_nonneg_left hle (abs_nonneg _)).trans
      (le_mul_of_one_le_right (mul_nonneg (abs_nonneg _) (integral_nonneg (fun _ ↦ abs_nonneg _)))
        ((one_le_div hD).mpr hdenom))
  · have hsm : |s / m| < t / m / 2 := by
      rw [abs_div, abs_of_pos hm₀, show t / m / 2 = (t / 2) / m by ring]
      exact div_lt_div_of_pos_right (lt_of_not_ge hs) hm₀
    have hz₁ : R < |t / m + s / m| := by
      apply lt_of_lt_of_le _ (le_abs_self _)
      linarith [(abs_lt.mp hsm).1]
    have hz₂ : R < |t / m - s / m| := by
      apply lt_of_lt_of_le _ (le_abs_self _)
      linarith [(abs_lt.mp hsm).2]
    simp only [f, samplingWeight_zero ha hz₁, samplingWeight_zero ha hz₂,
      add_zero, zero_div, mul_zero, norm_zero]
    have hJ : 0 ≤ J := integral_nonneg (fun _ ↦ abs_nonneg _)
    positivity

end LegendreConjecture.OneSidedZeros

namespace LegendreConjecture.IntegerSampling

open LegendreConjecture.OneSidedZeros MeasureTheory Real

private theorem integerTest_critical_real {η : ℝ → ℝ} (hη : SmoothBump η) {a : ℝ}
    (ha : 0 < a) {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    (logTransform (integerTest η a m) (1/2 + (t : ℂ) * Complex.I)).re =
      cos (t * log m) / sqrt m *
        ∫ v, η (v / m) * samplingKernel a v * cos (t / m * v) := by
  let M : ℝ := m
  let L := log M
  let K := samplingKernel a
  let G (v : ℝ) := η (v / M) * K v
  have hm₀ : 0 < M := Nat.cast_pos.mpr (by omega)
  have hG : Integrable G := sampling_cutoff_integrable hη ha M
  have hshift (x : ℝ) : integerTest η a m x = sqrt M * G (M * (x - L)) := by
    rw [integerTest]
    dsimp [G, K, M, L]
    rw [mul_div_cancel_left₀ _ hm₀.ne']
  have htest : Integrable (fun x ↦ (integerTest η a m x : ℂ)) := by
    simp_rw [hshift, Complex.ofReal_mul]
    refine Integrable.const_mul ?_ _
    have hg := ((Complex.ofRealCLM.integrable_comp hG).comp_mul_left'
      hm₀.ne').comp_sub_right L
    simpa only [Function.comp_apply, Complex.ofRealCLM_apply] using hg
  have hang : ∀ x : ℝ, ((1/2 : ℂ) + (t : ℂ) * Complex.I - 1/2) * x =
      ((t * x : ℝ) : ℂ) * Complex.I := by
    intro x
    push_cast
    ring
  rw [logTransform]
  simp_rw [hang]
  rw [complex_integral_re (integrable_as_exp_mul htest t)]
  have hshiftIntegral :
      (∫ x, (Complex.exp (↑(t * x) * Complex.I) * (integerTest η a m x : ℂ)).re) =
        (∫ x, sqrt M * (G (M * (x - L)) * cos (t * x))) := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re, hshift x]
    ring
  rw [hshiftIntegral, integral_const_mul]
  let H (v : ℝ) := G v * cos (t * L + (t / M) * v)
  have hscaled : (∫ x, G (M * (x - L)) * cos (t * x)) = (∫ v, H v) / M := by
    calc
      _ = ∫ x, H (M * (x - L)) := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        have ht : t * L + t / M * (M * (x - L)) = t * x := by
          field_simp
          ring
        simp [H, ht]
      _ = ∫ x, H (M * x) := integral_sub_right_eq_self (fun x ↦ H (M * x)) L
      _ = _ := by rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hm₀),
        smul_eq_mul, div_eq_mul_inv, mul_comm]
  have hsin : (∫ v, G v * sin (t / M * v)) = 0 := by
    refine real_integral_odd fun v ↦ ?_
    simp only [G, K, mul_neg, neg_div, hη.even (v / M), samplingKernel_even a v, sin_neg]
  have hcosInt : (∫ v, H v) = cos (t * L) * ∫ v, G v * cos (t / M * v) := by
    have hi : Integrable (fun v ↦ G v * sin (t / M * v)) :=
      hG.mono (hG.aestronglyMeasurable.mul
        (by fun_prop : Continuous (fun v ↦ sin (t / M * v))).aestronglyMeasurable)
        (ae_of_all _ fun v ↦ by
          simp only [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
    have heq : H = fun v ↦ cos (t * L) * (G v * cos (t / M * v)) -
        sin (t * L) * (G v * sin (t / M * v)) := by
      funext v
      dsimp only [H]
      rw [cos_add]
      ring
    rw [heq, integral_sub ((integrable_mul_cos hG _).const_mul _) (hi.const_mul _),
      integral_const_mul, integral_const_mul, hsin, mul_zero, sub_zero]
  rw [hscaled, hcosInt]
  have hs : 0 < sqrt M := sqrt_pos.mpr hm₀
  change _ = cos (t * L) / sqrt M * (∫ v, G v * cos (t / M * v))
  rw [show sqrt M * (cos (t * L) * (∫ v, G v * cos (t / M * v)) / M) =
    (sqrt M * sqrt M / M) * (cos (t * L) / sqrt M *
      (∫ v, G v * cos (t / M * v))) by field_simp,
    mul_self_sqrt hm₀.le, div_self hm₀.ne', one_mul]

/-- Smooth localization of the integer-centered kernel changes its critical-line transform
by a uniform quadratic error with a cubic frequency tail. -/
theorem sampling_critical_localization {η : ℝ → ℝ} (hη : SmoothBump η)
    {a : ℝ} (ha : 0 < a) : SamplingCriticalLocalization η a := by
  let R := π + 4 * a
  let J := ∫ v, |samplingKernel a v|
  let Q := ∫ v, v^2 * |samplingKernel a v|
  let M := ∫ s, (1 + |s|)^3 * |cosineDensity η s|
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hJ : 0 ≤ J := integral_nonneg (fun _ ↦ abs_nonneg _)
  have hQ : 0 ≤ Q := integral_nonneg (fun _ ↦ by positivity)
  have hM : 0 ≤ M := integral_nonneg (fun _ ↦ by positivity)
  let A := (1 + 2 * R)^3 * (M * Q) + 64 * J * M
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A, hA, fun m hm t ht ↦ ?_⟩
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hm₀ : 0 < (m : ℝ) := zero_lt_one.trans_le hm'
  have hd : 0 < 1 + t / m := by positivity
  let I := ∫ v, η (v / (m : ℝ)) * samplingKernel a v * cos (t / m * v)
  let W := samplingWeight a (t / m)
  have hc : |cos (t * log (m : ℝ)) / sqrt m| ≤ 1 := by
    rw [abs_div, abs_of_nonneg (sqrt_nonneg _), div_le_iff₀ (by positivity), one_mul]
    exact (abs_cos_le_one _).trans (by simpa using sqrt_le_sqrt hm')
  rw [integerTest_critical_real hη ha (by omega)]
  change |cos (t * log (m : ℝ)) / sqrt m * I - W * cos (t * log (m : ℝ)) / sqrt m| ≤ _
  rw [show W * cos (t * log (m : ℝ)) / sqrt m =
    cos (t * log (m : ℝ)) / sqrt m * W by ring, ← mul_sub, abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg (I - W)) hc).trans
  by_cases hnear : t ≤ 2 * R * m
  · have hy : t / m ≤ 2 * R := (div_le_iff₀ hm₀).2 hnear
    have hp : (1 + t / (m : ℝ))^3 ≤ (1 + 2 * R)^3 :=
      pow_le_pow_left₀ hd.le (by linarith) 3
    have herr : |I - W| ≤ M * Q / (m : ℝ)^2 := localized_cosine_near hη ha
    refine herr.trans ?_
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hbound : (M * Q) * (1 + t / (m : ℝ))^3 ≤ A := by
      calc
        _ ≤ (M * Q) * (1 + 2 * R)^3 := mul_le_mul_of_nonneg_left hp (mul_nonneg hM hQ)
        _ = (1 + 2 * R)^3 * (M * Q) := mul_comm _ _
        _ ≤ A := le_add_of_nonneg_right (by positivity)
    calc
      _ = (m : ℝ)^2 * ((M * Q) * (1 + t / (m : ℝ))^3) := by ring
      _ ≤ (m : ℝ)^2 * A := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = _ := mul_comm _ _
  · have hf := lt_of_not_ge hnear
    have hz : W = 0 := by
      apply samplingWeight_zero ha
      rw [abs_of_pos (by positivity : 0 < t / (m : ℝ))]
      change R < t / m
      have hh := (lt_div_iff₀ hm₀).mpr hf
      exact (le_mul_of_one_le_left hR (by norm_num : (1 : ℝ) ≤ 2)).trans_lt hh
    rw [hz, sub_zero, div_div]
    have herr : |I| ≤ 64 * J * M / ((m : ℝ)^2 * (1 + t / m)^3) :=
      localized_cosine_far hη ha hm' hf
    exact herr.trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (by positivity))

end LegendreConjecture.IntegerSampling

/-- info: 'LegendreConjecture.IntegerSampling.sampling_critical_localization' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.IntegerSampling.sampling_critical_localization
