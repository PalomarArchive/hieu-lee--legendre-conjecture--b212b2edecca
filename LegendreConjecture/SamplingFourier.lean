module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The angular Fourier transform of the integer sampling kernel. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open MeasureTheory Real Set
open scoped ContDiff FourierTransform Convolution

def samplingKernel (a v : ℝ) : ℝ := sinc (π * v) * sinc (a * v)^4

def samplingWeight (a y : ℝ) : ℝ :=
  (𝓕 (fun v : ℝ ↦ (samplingKernel a v : ℂ)) (-(y / (2 * π)))).re

theorem samplingKernel_even (a : ℝ) : (samplingKernel a).Even := by
  intro v
  simp [samplingKernel, mul_neg, sinc_neg]

theorem abs_samplingKernel_le_one (a v : ℝ) : |samplingKernel a v| ≤ 1 := by
  rw [samplingKernel, abs_mul, abs_pow]
  simpa using mul_le_mul (abs_sinc_le_one (π * v))
    (pow_le_pow_left₀ (abs_nonneg _) (abs_sinc_le_one (a * v)) 4) (by positivity) zero_le_one

theorem samplingKernel_smooth (a : ℝ) : ContDiff ℝ ∞ (samplingKernel a) := by
  have h : ContDiff ℝ ∞ sinc := by
    have hd : DifferentiableOn ℂ (dslope Complex.sin 0) univ :=
      (Complex.differentiableOn_dslope Filter.univ_mem).mpr
        Complex.differentiable_sin.differentiableOn
    have hcd : ContDiff ℂ ∞ (dslope Complex.sin 0) :=
      (hd.analyticOnNhd isOpen_univ).contDiff
    have he : sinc = Complex.reCLM ∘ dslope Complex.sin 0 ∘ Complex.ofRealCLM := by
      funext x
      rcases eq_or_ne x 0 with rfl | hx
      · simp [dslope_same]
      · simp [dslope_of_ne _ (Complex.ofReal_ne_zero.mpr hx), slope_def_field,
          ← Complex.ofReal_sin, ← Complex.ofReal_div, sinc_of_ne_zero hx]
    rw [he]
    exact Complex.reCLM.contDiff.comp
      ((hcd.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)
  unfold samplingKernel
  fun_prop

private theorem norm_samplingKernel_bound {a : ℝ} (ha : 0 < a) {v : ℝ} (hv : v ≠ 0) :
    ‖(samplingKernel a v : ℂ)‖ ≤ (1 / a^4) * |v|⁻¹ ^ 4 := by
  have hav : 0 < a * |v| := mul_pos ha (abs_pos.mpr hv)
  have h : |sinc (a * v)| ≤ 1 / (a * |v|) := by
    rw [sinc_of_ne_zero (mul_ne_zero ha.ne' hv), abs_div, abs_mul, abs_of_pos ha]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) hav.le
  rw [Complex.norm_real, Real.norm_eq_abs, samplingKernel, abs_mul, abs_pow]
  calc
    _ ≤ 1 * (1 / (a * |v|))^4 := mul_le_mul (abs_sinc_le_one _)
      (pow_le_pow_left₀ (abs_nonneg _) h 4) (by positivity) zero_le_one
    _ = _ := by rw [one_mul, one_div, mul_inv, mul_pow, inv_pow, one_div]


theorem samplingKernel_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : ℝ ↦ (samplingKernel a v : ℂ)) := by
  have hc := Complex.continuous_ofReal.comp (samplingKernel_smooth a).continuous
  refine (integrable_inv_one_add_sq.const_mul (2 * (1 + 1 / a^4))).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
  have hC : 0 < (1 : ℝ) / a^4 := by positivity
  change ‖(samplingKernel a v : ℂ)‖ ≤ 2 * (1 + 1/a^4) * (1 + v^2)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  by_cases hv : |v| ≤ 1
  · have h := abs_samplingKernel_le_one a v
    rw [Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ 1 * 2 := mul_le_mul h
        (by nlinarith [sq_abs v, mul_nonneg (sub_nonneg.mpr hv) (abs_nonneg v)])
        (by positivity) (by norm_num)
      _ ≤ _ := by linarith
  · have hv' : 1 < |v| := lt_of_not_ge hv
    have hv0 := abs_pos.mp (zero_lt_one.trans hv')
    calc
      _ ≤ (1/a^4 * |v|⁻¹ ^ 4) * (2 * v^2) :=
        mul_le_mul (norm_samplingKernel_bound ha hv0)
          (by nlinarith [sq_abs v, mul_nonneg (sub_nonneg.mpr hv'.le) (abs_nonneg v)])
          (by positivity) (by positivity)
      _ = (2 / a^4) / |v|^2 := by
        rw [← sq_abs v]
        field_simp
      _ ≤ 2 * (1 + 1/a^4) := by
        apply (div_le_iff₀ (by positivity)).2
        calc
          (2 : ℝ) / a^4 ≤ 2 * (1 + 1 / a^4) := by rw [← mul_one_div]; linarith
          _ ≤ _ := le_mul_of_one_le_right (by positivity)
            (one_le_pow₀ hv'.le)

theorem samplingKernel_first_moment {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : ℝ ↦ |v| * |samplingKernel a v|) := by
  have hc : Continuous fun v : ℝ ↦ |v| * |samplingKernel a v| :=
    continuous_abs.mul (samplingKernel_smooth a).continuous.abs
  refine (integrable_inv_one_add_sq.const_mul (2 * (1 + 1 / a^4))).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
  have hC : 0 < (1 : ℝ) / a^4 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  change |v| * |samplingKernel a v| ≤ 2 * (1 + 1/a^4) * (1 + v^2)⁻¹
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  by_cases hv : |v| ≤ 1
  · have hv₂ : v^2 ≤ 1 := by nlinarith [sq_abs v, mul_nonneg (sub_nonneg.mpr hv) (abs_nonneg v)]
    calc
      _ ≤ (1 * 1) * 2 := mul_le_mul
        (mul_le_mul hv (abs_samplingKernel_le_one a v) (abs_nonneg _) zero_le_one)
        (by linarith) (by positivity) (by norm_num)
      _ ≤ _ := by linarith
  · have hv' : 1 < |v| := lt_of_not_ge hv
    have hv₀ := abs_pos.mp (zero_lt_one.trans hv')
    have hv₂ : 1 ≤ v^2 := by nlinarith [sq_abs v, mul_nonneg (sub_nonneg.mpr hv'.le) (abs_nonneg v)]
    have hf := norm_samplingKernel_bound ha hv₀
    rw [Complex.norm_real, Real.norm_eq_abs] at hf
    calc
      _ = |samplingKernel a v| * (|v| * (1 + v^2)) := by ring
      _ ≤ (1/a^4 * |v|⁻¹ ^ 4) * (2 * |v|^4) := by
        refine mul_le_mul hf ?_ (by positivity) (by positivity)
        calc
          _ ≤ |v| * (2 * v^2) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
          _ = 2 * |v|^3 := by rw [← sq_abs v]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv'.le (by decide)) (by norm_num)
      _ = 2 / a^4 := by field_simp
      _ ≤ _ := by rw [← mul_one_div]; linarith

/-- The zero-frequency weight is the integral of the physical sampling kernel. -/
theorem samplingWeight_at_zero {a : ℝ} (ha : 0 < a) :
    samplingWeight a 0 = ∫ v : ℝ, samplingKernel a v := by
  rw [samplingWeight, Real.fourier_real_eq_integral_exp_smul]
  simp only [zero_div, neg_zero, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul]
  simpa using (integral_re (samplingKernel_integrable ha)).symm

private def freqBox (A : ℝ) : ℝ → ℂ :=
  (Ioc (-A) A).indicator (fun _ ↦ ((2 * A : ℝ) : ℂ)⁻¹)

private theorem freqBox_integrable (A : ℝ) : Integrable (freqBox A) :=
  (integrableOn_const (measure_Ioc_lt_top (μ := volume)).ne).integrable_indicator measurableSet_Ioc

private theorem fourier_freqBox {A : ℝ} (hA : 0 < A) (u : ℝ) :
    𝓕 (freqBox A) u = (sinc (2 * π * A * u) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have he : (fun t : ℝ ↦ Complex.exp (↑(-2 * π * t * u) * Complex.I) • freqBox A t) =
      (Ioc (-A) A).indicator
        (fun t ↦ Complex.exp (↑(-2 * π * t * u) * Complex.I) * ((2 * A : ℝ) : ℂ)⁻¹) := by
    funext t
    by_cases ht : t ∈ Ioc (-A) A <;> simp [freqBox, ht, smul_eq_mul]
  rw [he, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_mul_const]
  let r := -2 * π * u
  have hr (t : ℝ) : -2 * π * t * u = r * t := by dsimp [r]; ring
  simp_rw [hr]
  by_cases h : r = 0
  · have hu : u = 0 := (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) pi_ne_zero)
    simp only [h, hu, zero_mul, mul_zero, Complex.ofReal_zero, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one, sinc_zero, Complex.ofReal_one]
    rw [show A - -A = 2 * A by ring, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity))]
  · have hs := intervalIntegral.integral_comp_mul_left
      (f := fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
      (a := -A) (b := A) h
    change (∫ t in -A..A, Complex.exp (↑(r * t) * Complex.I)) = _ at hs
    rw [mul_neg, integral_exp_mul_I_eq_sinc] at hs
    rw [hs]
    have harg : r * A = -(2 * π * A * u) := by dsimp [r]; ring
    simp only [← Complex.ofReal_inv, Complex.real_smul]
    norm_cast
    rw [show Real.sinc (2 * π * A * u) = Real.sinc (r * A) by rw [harg, sinc_neg]]
    field_simp

private def widen (A : ℝ) (G : ℝ → ℂ) : ℝ → ℂ :=
  freqBox A ⋆[ContinuousLinearMap.mul ℂ ℂ] G

private theorem widen_interval {A : ℝ} (hA : 0 < A) (G : ℝ → ℂ) (x : ℝ) :
    widen A G x = ((2 * A : ℝ) : ℂ)⁻¹ * (∫ t in x - A..x + A, G t) := by
  rw [widen, convolution_mul]
  have he : (fun t ↦ freqBox A t * G (x - t)) =
      (Ioc (-A) A).indicator (fun t ↦ ((2 * A : ℝ) : ℂ)⁻¹ * G (x - t)) := by
    funext t
    by_cases ht : t ∈ Ioc (-A) A <;> simp [freqBox, ht]
  rw [he, integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_const_mul]
  congr 1
  calc
    _ = ∫ t in -A..A, G (x + t) := by
      simpa only [sub_eq_add_neg, neg_neg] using
        intervalIntegral.integral_comp_neg (a := -A) (b := A) (fun t ↦ G (x + t))
    _ = _ := by
      simpa only [sub_eq_add_neg] using
        intervalIntegral.integral_comp_add_left (a := -A) (b := A) G x

private theorem widen_continuous {A : ℝ} (hA : 0 < A) {G : ℝ → ℂ} (hG : Integrable G) :
    Continuous (widen A G) := by
  have hi (x : ℝ) : IntervalIntegrable G volume 0 x := hG.intervalIntegrable
  have hp := hG.continuous_primitive 0
  have he : widen A G = fun x ↦ ((2 * A : ℝ) : ℂ)⁻¹ *
      ((∫ t in (0 : ℝ)..x + A, G t) - ∫ t in (0 : ℝ)..x - A, G t) := by
    ext x
    rw [widen_interval hA, intervalIntegral.integral_interval_sub_left (hi _) (hi _)]
  rw [he]
  exact continuous_const.mul ((hp.comp (continuous_id.add_const A)).sub
    (hp.comp (continuous_id.sub continuous_const)))

private theorem widen_window {A B D : ℝ} (hA : 0 < A) {G : ℝ → ℂ}
    (hG : ∀ x, B < |x| → G x = 0) (h₁ : ∀ x, |x| < D → G x = 1) :
    (∀ x, B + A < |x| → widen A G x = 0) ∧
      (∀ x, |x| < D - A → widen A G x = 1) := by
  have hbounds (x : ℝ) : x - A ≤ x + A := by linarith
  constructor
  · intro x hx
    rw [widen_interval hA]
    have hz : (∫ t in x - A..x + A, G t) = 0 := by
      rw [← intervalIntegral.integral_zero (a := x - A) (b := x + A) (E := ℂ)]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (hbounds x)] at ht
      apply hG
      have hd : |x - t| ≤ A := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h := abs_add_le (x - t) t
      rw [sub_add_cancel] at h
      linarith
    simp [hz]
  · intro x hx
    rw [widen_interval hA]
    have hone : (∫ t in x - A..x + A, G t) = (∫ _ in x - A..x + A, (1 : ℂ)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le (hbounds x)] at ht
      apply h₁
      have hd : |t - x| ≤ A := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h := abs_add_le (t - x) x
      rw [sub_add_cancel] at h
      linarith
    rw [hone, intervalIntegral.integral_const, Complex.real_smul, mul_one,
      show x + A - (x - A) = 2 * A by ring, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    norm_cast
    field_simp

private def samplingDensity (A : ℝ) : ℕ → ℝ → ℂ
  | 0 => freqBox (1/2)
  | n + 1 => widen A (samplingDensity A n)

private theorem samplingDensity_spec {A : ℝ} (hA : 0 < A) (n : ℕ) :
    Integrable (samplingDensity A n) ∧
    (∀ x, 1/2 + n * A < |x| → samplingDensity A n x = 0) ∧
    (∀ x, |x| < 1/2 - n * A → samplingDensity A n x = 1) := by
  induction n with
  | zero =>
    refine ⟨freqBox_integrable _, ?_, ?_⟩
    · intro x hx
      simp only [Nat.cast_zero, zero_mul, add_zero] at hx
      have hn : x ∉ Ioc (-(1/2 : ℝ)) (1/2) := by
        intro h
        exact hx.not_ge (abs_le.mpr ⟨h.1.le,h.2⟩)
      rw [samplingDensity, freqBox, Set.indicator_of_notMem hn]
    · intro x hx
      simp only [Nat.cast_zero, zero_mul, sub_zero, abs_lt] at hx
      have hx' : x ∈ Ioc (-(1/2 : ℝ)) (1/2) := ⟨hx.1,hx.2.le⟩
      norm_num [samplingDensity, freqBox, hx']
  | succ n ih =>
    obtain ⟨hi,hz,ho⟩ := ih
    have hz' (x : ℝ) (hx : (1/2 + n * A) + A < |x|) :
        widen A (samplingDensity A n) x = 0 :=
      (widen_window hA hz ho).1 x hx
    have ho' (x : ℝ) (hx : (1/2 - n * A) - A > |x|) :
        widen A (samplingDensity A n) x = 1 :=
      (widen_window hA hz ho).2 x hx
    have hcomp : HasCompactSupport (widen A (samplingDensity A n)) := by
      let R := (1/2 + n * A) + A
      refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun x hx ↦ hz' x ?_
      exact lt_of_not_ge (fun h ↦ hx (abs_le.mp h))
    refine ⟨(widen_continuous hA hi).integrable_of_hasCompactSupport hcomp, ?_, ?_⟩
    · intro x hx
      exact hz' x (by push_cast at hx; linarith)
    · intro x hx
      exact ho' x (by push_cast at hx; linarith)

private theorem fourier_samplingDensity {A : ℝ} (hA : 0 < A) (n : ℕ) (v : ℝ) :
    𝓕 (samplingDensity A n) v = (↑(sinc (π * v) * sinc (2 * π * A * v)^n) : ℂ) := by
  induction n with
  | zero =>
    rw [samplingDensity, fourier_freqBox (by norm_num : 0 < (1/2 : ℝ))]
    simp only [pow_zero, mul_one]
    congr 2
    ring
  | succ n ih =>
    rw [samplingDensity, widen, Real.fourier_mul_convolution_eq (freqBox_integrable _)
      (samplingDensity_spec hA n).1, fourier_freqBox hA, ih]
    push_cast
    rw [pow_succ]
    ring

private theorem samplingWeight_eq_density {a : ℝ} (ha : 0 < a) (y : ℝ) :
    samplingWeight a y = (samplingDensity (a / (2 * π)) 4 (y / (2 * π))).re := by
  let A := a / (2 * π)
  have hA : 0 < A := by dsimp [A]; positivity
  have hf : 𝓕 (samplingDensity A 4) = fun v : ℝ ↦ (samplingKernel a v : ℂ) := by
    ext v : 1
    rw [fourier_samplingDensity hA, samplingKernel]
    congr 3
    dsimp [A]
    field_simp
  have hi₄ : Integrable (samplingDensity A 4) := (samplingDensity_spec hA 4).1
  have hc : Continuous (samplingDensity A 4) :=
    widen_continuous hA (samplingDensity_spec hA 3).1
  have hfi : Integrable (𝓕 (samplingDensity A 4)) := by rw [hf]; exact samplingKernel_integrable ha
  have hinv := hc.fourierInv_fourier_eq hi₄ hfi
  rw [hf] at hinv
  simpa only [samplingWeight, ← fourierInv_eq_fourier_neg] using
    congrArg Complex.re (congrFun hinv (y / (2 * π)))

theorem samplingWeight_zero {a y : ℝ} (ha : 0 < a) (hy : π + 4 * a < |y|) :
    samplingWeight a y = 0 := by
  rw [samplingWeight_eq_density ha]
  have hA : 0 < a / (2 * π) := by positivity
  rw [(samplingDensity_spec hA 4).2.1]
  · simp
  · rw [abs_div, abs_of_pos (by positivity : 0 < 2 * π), lt_div_iff₀ (by positivity)]
    push_cast
    convert hy using 1
    field_simp

theorem samplingWeight_one {a y : ℝ} (ha : 0 < a) (hy : |y| < π - 4 * a) :
    samplingWeight a y = 1 := by
  rw [samplingWeight_eq_density ha]
  have hA : 0 < a / (2 * π) := by positivity
  rw [(samplingDensity_spec hA 4).2.2]
  · simp
  · rw [abs_div, abs_of_pos (by positivity : 0 < 2 * π), div_lt_iff₀ (by positivity)]
    push_cast
    convert hy using 1
    field_simp

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.samplingWeight_zero' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.samplingWeight_zero
