module

public import LegendreConjecture.PairContourErrors
public import LegendreConjecture.PairRatios

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The contour comparison with the differentiated ratios error retained, as in
Gou–Wang–Xu, §5.2. The analytic inputs are stated before the contour errors are absorbed. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Complex Filter MeasureTheory Set
open scoped Interval Topology

/-- The differentiated main term `K_H` from (5.5). -/
@[expose] noncomputable def pairContourMain (H : ℝ) (z : ℂ) : ℂ :=
  (H : ℂ) * pairP₁ z + pairW H z * pairC₁ z

/-- The full logarithmic-derivative moment `𝒵_H` from (5.10). -/
@[expose] noncomputable def pairContourMoment (H r : ℝ) : ℂ :=
  ∫ t in H..2 * H, pairZetaIntegrand H r t

/-- Equation (5.6) with the existing differentiated error. -/
theorem pairContourMoment_eq_main_add_error (H r : ℝ) :
    pairContourMoment H r = pairContourMain H (pairRatioShift H r) + pairRatioError H r := by
  unfold pairContourMoment pairContourMain pairRatioError
  ring

/-- The coefficient of `z⁻¹` in the shifted main term. -/
@[expose] noncomputable def pairContourResidue (H : ℝ) : ℝ :=
  ∫ t in H..2 * H, Real.log (t / (2 * Real.pi))

/-- The swapped weight equals the block length at the origin. -/
theorem pairW_zero (H : ℝ) : pairW H 0 = H := by
  simp only [pairW, neg_zero, cpow_zero, intervalIntegral.integral_const,
    Complex.real_smul, mul_one, ofReal_sub, ofReal_mul, ofReal_ofNat]
  ring

/-- The exact swapped weight from (5.5), away from its removable denominator. -/
theorem pairW_eq_cpow_div {H : ℝ} (hH : 0 < H) {z : ℂ} (hz : z ≠ 1) :
    pairW H z = (2 * Real.pi : ℝ) •
      ((((2 * H / (2 * Real.pi) : ℝ) : ℂ) ^ (1 - z) -
        ((H / (2 * Real.pi) : ℝ) : ℂ) ^ (1 - z)) / (1 - z)) := by
  have hp : 0 < 2 * Real.pi := by positivity
  have hb : H / (2 * Real.pi) ≤ 2 * H / (2 * Real.pi) :=
    div_le_div_of_nonneg_right (by linarith) hp.le
  have hr : -z ≠ -1 := fun h ↦ hz (neg_injective h)
  have ha : (0 : ℝ) ∉ [[H / (2 * Real.pi), 2 * H / (2 * Real.pi)]] := by
    rw [uIcc_of_le hb]
    exact fun h ↦ (div_pos hH hp).not_ge h.1
  rw [pairW, intervalIntegral.integral_comp_div (fun t : ℝ ↦ (t : ℂ) ^ (-z)) hp.ne',
    integral_cpow (Or.inr ⟨hr, ha⟩)]
  rw [show -z + 1 = 1 - z by ring]

/-- Differentiating the actual swapped weight supplies the sign and normalization
of the simple pole after cancellation of the two double poles. -/
theorem hasDerivAt_pairW_zero {H : ℝ} (hH : 0 < H) :
    HasDerivAt (pairW H) (-(pairContourResidue H : ℂ)) 0 := by
  let μ := volume.restrict (Icc H (2 * H))
  let L (t : ℝ) : ℂ := (Real.log (max H t / (2 * Real.pi)) : ℂ)
  let F (z : ℂ) (t : ℝ) := Complex.exp (-z * L t)
  let F' (z : ℂ) (t : ℝ) := -L t * Complex.exp (-z * L t)
  have hcL : Continuous L := Complex.continuous_ofReal.comp
    (((continuous_const.max continuous_id).div_const _).log fun t ↦
      (div_pos (hH.trans_le (le_max_left _ _)) (by positivity)).ne')
  have hcF (z : ℂ) : Continuous (F z) := Complex.continuous_exp.comp (continuous_const.mul hcL)
  have hcF' : Continuous (fun p : ℂ × ℝ ↦ F' p.1 p.2) :=
    (hcL.comp continuous_snd).neg.mul
      (Complex.continuous_exp.comp (continuous_fst.neg.mul (hcL.comp continuous_snd)))
  have hdiff (t : ℝ) (z : ℂ) : HasDerivAt (fun w ↦ F w t) (F' z t) z := by
    convert (((hasDerivAt_id z).neg.mul_const (L t)).cexp) using 1 <;> simp [F, F', mul_comm]
  have hcompact : IsCompact (Metric.closedBall (0 : ℂ) 1 ×ˢ Icc H (2 * H)) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨D, hD⟩ := hcompact.exists_bound_of_continuousOn hcF'.continuousOn
  have hd : HasDerivAt (fun z ↦ ∫ t, F z t ∂μ) (∫ t, F' 0 t ∂μ) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (Metric.ball_mem_nhds _ zero_lt_one)
      (Eventually.of_forall fun z ↦ (hcF z).aestronglyMeasurable)
      ((hcF 0).continuousOn.integrableOn_Icc)
      ((hcF'.comp (by fun_prop : Continuous (fun t : ℝ ↦ ((0 : ℂ), t)))).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Icc).mpr <| ae_of_all _ fun t ht z hz ↦
        hD (z, t) ⟨Metric.ball_subset_closedBall hz, ht⟩) (integrable_const D)
      (ae_of_all _ fun t z _ ↦ hdiff t z)).2
  have hH' : H ≤ 2 * H := by linarith
  have hW (z : ℂ) : (∫ t, F z t ∂μ) = pairW H z := by
    rw [pairW, intervalIntegral.integral_of_le hH', ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    have ht' : 0 < t / (2 * Real.pi) := div_pos (hH.trans_le ht.1) (by positivity)
    change F z t = ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (-z)
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht'.ne'), ← ofReal_log ht'.le]
    simp [F, L, max_eq_right ht.1, mul_comm]
  have hR : (∫ t, F' 0 t ∂μ) = -(pairContourResidue H : ℂ) := by
    rw [pairContourResidue, ← intervalIntegral.integral_ofReal,
      intervalIntegral.integral_of_le hH', ← integral_Icc_eq_integral_Ioc, ← integral_neg]
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp [F', L, max_eq_right ht.1]
  rwa [show (fun z ↦ ∫ t, F z t ∂μ) = pairW H from funext hW, hR] at hd

/-- If the unswapped and swapped kernels have the respective double poles in
§5.2, the actual `K_H` has the stated simple residue. -/
theorem tendsto_pairContourMain_residue {H : ℝ} (hH : 0 < H) {p c : ℂ}
    (hp : Tendsto (fun z : ℂ ↦ pairP₁ z - (z ^ 2)⁻¹) (𝓝[≠] 0) (𝓝 p))
    (hc : Tendsto (fun z : ℂ ↦ pairC₁ z + (z ^ 2)⁻¹) (𝓝[≠] 0) (𝓝 c)) :
    Tendsto (fun z : ℂ ↦ z * pairContourMain H z) (𝓝[≠] 0) (𝓝 (pairContourResidue H : ℂ)) := by
  have hd := hasDerivAt_pairW_zero hH
  have hw : Tendsto (pairW H) (𝓝[≠] (0 : ℂ)) (𝓝 (pairW H 0)) :=
    hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  rw [pairW_zero] at hw
  have hz : Tendsto (fun z : ℂ ↦ z) (𝓝[≠] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hD := hd.tendsto_slope_zero.neg
  simp only [zero_add, neg_neg, smul_eq_mul, pairW_zero] at hD
  have h := (((tendsto_const_nhds (x := (H : ℂ))).mul (hz.mul hp)).add
    (hw.mul (hz.mul hc))).add hD
  simp only [zero_mul, mul_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz' : z ≠ 0 := hz
  unfold pairContourMain
  field_simp [hz']
  ring

/-- The two summands in (5.11), written without the constant in front of the integral. -/
@[expose] noncomputable def pairContourIntegrand (V H : ℝ) (positive : Bool) (z : ℂ) : ℂ :=
  pairGaussianTriangle (pairWidth H) (I * z) * (V : ℂ) ^ (if positive then z else -z) *
    pairContourMain H z

/-- Both phase factors and the Gaussian have value one at zero, so neither
changes the residue of the actual contour kernel. -/
theorem tendsto_pairContourIntegrand_residue {V H : ℝ} (hV : 0 < V) (hM : 0 < pairWidth H)
    (positive : Bool)
    (hK : Tendsto (fun z : ℂ ↦ z * pairContourMain H z) (𝓝[≠] 0)
      (𝓝 (pairContourResidue H : ℂ))) :
    Tendsto (fun z : ℂ ↦ z * pairContourIntegrand V H positive z) (𝓝[≠] 0)
      (𝓝 (pairContourResidue H : ℂ)) := by
  have hφ : Continuous (fun z : ℂ ↦ pairGaussianTriangle (pairWidth H) (I * z)) :=
    (continuous_pairGaussianTriangle hM.le).comp (continuous_const.mul continuous_id)
  have he : Continuous (fun z : ℂ ↦ (V : ℂ) ^ (if positive then z else -z)) :=
    Continuous.const_cpow (by
      cases positive
      · exact continuous_neg
      · exact continuous_id)
      (Or.inl (ofReal_ne_zero.mpr hV.ne'))
  have hh := ((hφ.mul he).continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))).mul hK
  simp only [Pi.mul_apply, mul_zero, pairGaussianTriangle_zero hM, neg_zero, ite_self, cpow_zero,
    one_mul] at hh
  apply hh.congr
  intro z
  unfold pairContourIntegrand
  ring

/-- Positive vertical parameterization, before multiplication by `i`. -/
@[expose] noncomputable def pairContourVertical (f : ℂ → ℂ) (a r : ℝ) : ℂ :=
  f ((a : ℂ) + r * I)

/-- The contribution from the two horizontal edges of a positively oriented rectangle. -/
@[expose] noncomputable def pairContourHorizontal (f : ℂ → ℂ) (a b R : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (-R : ℝ) * I)) - ∫ x : ℝ in a..b, f ((x : ℂ) + R * I)

/-- Equation (5.10) and the Gaussian truncation of its full mixed moment, prior to
insertion of the ratios main term. The tail estimate is allowed a uniform fixed bound. -/
structure PairMixedContourData (n : ℕ) (H B C₀ C₃ : ℝ) : Prop where
  moment_integrable : Integrable (fun r : ℝ ↦ pairRatioWeight n H r * pairContourMoment H r)
  moment_error : |pairCorrelation n H -
      (∫ r : ℝ, pairRatioWeight n H r * pairContourMoment H r).re / (2 * Real.pi ^ 2)| ≤
    C₀ * pairContourMomentError B H
  tail_bound : ‖∫ r in (Ioc (pairRatioLower H) (pairRatioUpper H))ᶜ,
      pairRatioWeight n H r * pairContourMoment H r‖ ≤ C₃

/-- The local analytic and growth inputs for the two shifts of (5.11). The left
shift uses the holomorphic remainder after subtraction of the pole. -/
structure PairMainContourData (V H C₁ C₂ C₄ : ℝ) : Prop where
  left_integrable : Integrable (pairContourVertical (pairContourIntegrand V H true) (-1 / 4))
  right_integrable : Integrable (pairContourVertical (pairContourIntegrand V H false) (1 / 4))
  positive_original_integrable :
    Integrable (pairContourVertical (pairContourIntegrand V H true) (2 * pairSigma H))
  negative_original_integrable :
    Integrable (pairContourVertical (pairContourIntegrand V H false) (2 * pairSigma H))
  positive_regular : ∃ g : ℂ → ℂ,
    (∀ z ∈ Icc (-1 / 4) (2 * pairSigma H) ×ℂ (univ : Set ℝ), z ≠ 0 →
      pairContourIntegrand V H true z = (pairContourResidue H : ℂ) / z + g z) ∧
    DifferentiableOn ℂ g (Icc (-1 / 4) (2 * pairSigma H) ×ℂ (univ : Set ℝ)) ∧
    Tendsto (pairContourHorizontal g (-1 / 4) (2 * pairSigma H)) atTop (𝓝 0)
  negative_regular : DifferentiableOn ℂ (pairContourIntegrand V H false)
    (Icc (2 * pairSigma H) (1 / 4) ×ℂ (univ : Set ℝ))
  negative_decay : Tendsto (pairContourHorizontal (pairContourIntegrand V H false)
    (2 * pairSigma H) (1 / 4)) atTop (𝓝 0)
  shifted_bound :
    ‖∫ r : ℝ, pairContourVertical (pairContourIntegrand V H true) (-1 / 4) r‖ +
      ‖∫ r : ℝ, pairContourVertical (pairContourIntegrand V H false) (1 / 4) r‖ ≤
    C₁ * pairContourUnswappedError V H + C₂ * pairContourSwappedError V H
  main_tail_bound : ‖∫ r in (Ioc (pairRatioLower H) (pairRatioUpper H))ᶜ,
      (pairContourVertical (pairContourIntegrand V H true) (2 * pairSigma H) r +
        pairContourVertical (pairContourIntegrand V H false) (2 * pairSigma H) r) / 2‖ ≤ C₄

private theorem pairGaussianTriangle_neg (M : ℝ) (z : ℂ) :
    pairGaussianTriangle M (-z) = pairGaussianTriangle M z := by
  unfold pairGaussianTriangle
  congr 1
  let f (t : ℝ) := ((1 - |t| / M : ℝ) : ℂ) * Complex.exp (-(z - t) ^ 2)
  calc
    _ = ∫ t in -M..M, f (-t) := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [f, abs_neg, ofReal_neg]
      rw [show -z - (t : ℂ) = -(z - -(t : ℂ)) by ring, neg_sq]
    _ = _ := by simpa [f] using intervalIntegral.integral_comp_neg (a := -M) (b := M) f

/-- Equation (5.11) at the original vertical line, pointwise in its ordinate. -/
theorem pairContour_weight_mul_main (n : ℕ) (H r : ℝ) :
    pairRatioWeight n H r * pairContourMain H (pairRatioShift H r) =
      (pairContourVertical (pairContourIntegrand (squareCenter n) H true) (2 * pairSigma H) r +
        pairContourVertical (pairContourIntegrand (squareCenter n) H false)
          (2 * pairSigma H) r) / 2 := by
  let z := pairRatioShift H r
  let w : ℂ := r - (2 * pairSigma H : ℝ) * I
  let V := squareCenter n
  have hV : 0 < V := by unfold V squareCenter; positivity
  have hw : w * I = z := by
    unfold w z pairRatioShift
    calc
      _ = r * I - (2 * pairSigma H : ℝ) * (I * I) := by ring
      _ = _ := by rw [I_mul_I]; ring
  have hw' : -w = I * z := by
    rw [← hw, ← mul_assoc, mul_comm I w, mul_assoc, I_mul_I, mul_neg_one]
  have hf := pairGaussianTriangle_neg (pairWidth H) w
  rw [hw'] at hf
  have hc : 2 * Complex.cos (w * (Real.log V : ℂ)) = (V : ℂ) ^ z + (V : ℂ) ^ (-z) := by
    rw [two_cos, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hV.ne'),
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr hV.ne'), ← ofReal_log hV.le]
    rw [show w * (Real.log V : ℂ) * I = (Real.log V : ℂ) * z by rw [← hw]; ring,
      show -(w * (Real.log V : ℂ)) * I = (Real.log V : ℂ) * -z by rw [← hw]; ring]
  change pairGaussianTriangle (pairWidth H) w * Complex.cos (w * (Real.log V : ℂ)) *
    pairContourMain H z = _
  unfold pairContourVertical pairContourIntegrand
  change pairGaussianTriangle (pairWidth H) w * Complex.cos (w * (Real.log V : ℂ)) *
    pairContourMain H z =
    (pairGaussianTriangle (pairWidth H) (I * z) * (V : ℂ) ^ z * pairContourMain H z +
      pairGaussianTriangle (pairWidth H) (I * z) * (V : ℂ) ^ (-z) * pairContourMain H z) / 2
  rw [hf.symm]
  calc
    _ = pairGaussianTriangle (pairWidth H) (I * z) *
        (2 * Complex.cos (w * (Real.log V : ℂ))) * pairContourMain H z / 2 := by ring
    _ = _ := by rw [hc]; ring

private theorem rectangle_vertical_difference {f : ℂ → ℂ} {a b R : ℝ}
    (hab : a ≤ b) (hR : 0 ≤ R)
    (hf : DifferentiableOn ℂ f (Icc a b ×ℂ (univ : Set ℝ))) :
    (∫ t in -R..R, pairContourVertical f b t) - (∫ t in -R..R, pairContourVertical f a t) =
      I * pairContourHorizontal f a b R := by
  have hr := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + (-R : ℝ) * I) ((b : ℂ) + R * I) (by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        sub_zero, add_zero, add_im, mul_im, mul_one, zero_add, uIcc_of_le hab,
        uIcc_of_le (show -R ≤ R by linarith)]
      exact hf.mono fun z hz ↦ ⟨hz.1, trivial⟩)
  simp only [pairContourVertical, pairContourHorizontal] at *
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
    sub_zero, add_zero, add_im, mul_im, mul_one, zero_add, smul_eq_mul] at hr
  apply (mul_left_cancel₀ I_ne_zero)
  rw [mul_sub, ← mul_assoc, I_mul_I, neg_one_mul]
  linear_combination hr

private theorem tendsto_re_vertical {f : ℂ → ℂ} {a : ℝ}
    (h : Integrable (pairContourVertical f a)) :
    Tendsto (fun R : ℝ ↦ (∫ r in -R..R, pairContourVertical f a r).re) atTop
      (𝓝 (∫ r : ℝ, pairContourVertical f a r).re) :=
  Complex.continuous_re.continuousAt.tendsto.comp
    (intervalIntegral_tendsto_integral h tendsto_neg_atTop_atBot tendsto_id)

private theorem re_integral_vertical_pole (C a R : ℝ) (ha : a ≠ 0) :
    (∫ r in -R..R, (C : ℂ) / ((a : ℂ) + r * I)).re = C * (2 * Real.arctan (R / a)) := by
  have hi : IntervalIntegrable (fun r : ℝ ↦ (C : ℂ) / ((a : ℂ) + r * I)) volume (-R) R :=
    (continuous_const.div (by fun_prop) fun r h ↦
      ha (by simpa using congrArg Complex.re h)).intervalIntegrable _ _
  change Complex.reCLM (∫ r in -R..R, (C : ℂ) / ((a : ℂ) + r * I)) = _
  rw [← Complex.reCLM.intervalIntegral_comp_comm hi]
  change (∫ r in -R..R, ((C : ℂ) / ((a : ℂ) + r * I)).re) = _
  have he (r : ℝ) : ((C : ℂ) / ((a : ℂ) + r * I)).re = C * (a / (a ^ 2 + r ^ 2)) := by
    rw [Complex.div_re, Complex.normSq_apply]
    simp only [ofReal_re, ofReal_im, add_re, add_im, mul_re, mul_im, I_re, I_im,
      mul_zero, sub_zero, add_zero, mul_one, zero_add]
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, integral_div_sq_add_sq, neg_div, Real.arctan_neg]
  ring

private theorem tendsto_re_vertical_pole_pos (C : ℝ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun R : ℝ ↦ (∫ r in -R..R, (C : ℂ) / ((a : ℂ) + r * I)).re) atTop
      (𝓝 (C * Real.pi)) := by
  have h := (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
    (Filter.Tendsto.atTop_div_const ha tendsto_id)
  have hh := (h.const_mul 2).const_mul C
  rw [show C * (2 * (Real.pi / 2)) = C * Real.pi by ring] at hh
  exact hh.congr fun R ↦ (re_integral_vertical_pole C a R ha.ne').symm

private theorem tendsto_re_vertical_pole_neg (C : ℝ) {a : ℝ} (ha : a < 0) :
    Tendsto (fun R : ℝ ↦ (∫ r in -R..R, (C : ℂ) / ((a : ℂ) + r * I)).re) atTop
      (𝓝 (-C * Real.pi)) := by
  refine (tendsto_re_vertical_pole_pos (-C) (neg_pos.mpr ha)).congr fun R ↦ ?_
  rw [re_integral_vertical_pole _ _ _ (neg_ne_zero.mpr ha.ne),
    re_integral_vertical_pole _ _ _ ha.ne, div_neg, Real.arctan_neg]
  ring

/-- The main contour on the original line splits into the two displaced vertical
integrals and the residue crossed during the left shift. -/
theorem pairContour_shift {V H C₁ C₂ C₄ : ℝ} (hσ : 0 < 2 * pairSigma H)
    (hσ' : 2 * pairSigma H ≤ 1 / 4) (h : PairMainContourData V H C₁ C₂ C₄) :
    let fPlus := pairContourIntegrand V H true
    let fMinus := pairContourIntegrand V H false
    (∫ r : ℝ, pairContourVertical fPlus (2 * pairSigma H) r).re +
      (∫ r : ℝ, pairContourVertical fMinus (2 * pairSigma H) r).re =
      2 * Real.pi * pairContourResidue H +
        (∫ r : ℝ, pairContourVertical fPlus (-1 / 4) r).re +
        (∫ r : ℝ, pairContourVertical fMinus (1 / 4) r).re := by
  let a := 2 * pairSigma H
  let fPlus := pairContourIntegrand V H true
  let fMinus := pairContourIntegrand V H false
  let C := pairContourResidue H
  dsimp only
  obtain ⟨g, hEq, hg, hDec⟩ := h.positive_regular
  have ha : 0 < a := hσ
  have hleft : (-1 / 4 : ℝ) ≤ a := by linarith
  have hpoint (b : ℝ) (hb : b ∈ Icc (-1 / 4) a) (hb₀ : b ≠ 0) (r : ℝ) :
      pairContourVertical fPlus b r = (C : ℂ) / ((b : ℂ) + r * I) + pairContourVertical g b r :=
    hEq _ ⟨by simpa using hb, trivial⟩ (fun hz ↦ hb₀ (by simpa using congrArg Complex.re hz))
  have hseg (b : ℝ) (hb : b ∈ Icc (-1 / 4) a) (hb₀ : b ≠ 0) (R : ℝ) :
      (∫ r in -R..R, pairContourVertical g b r).re =
        (∫ r in -R..R, pairContourVertical fPlus b r).re -
          (∫ r in -R..R, (C : ℂ) / ((b : ℂ) + r * I)).re := by
    have hi : IntervalIntegrable (pairContourVertical g b) volume (-R) R := by
      apply Continuous.intervalIntegrable
      have hline : Continuous (fun r : ℝ ↦ (b : ℂ) + r * I) := by fun_prop
      exact hg.continuousOn.comp_continuous hline (fun r ↦ ⟨by simpa using hb, trivial⟩)
    have hi' : IntervalIntegrable (fun r : ℝ ↦ (C : ℂ) / ((b : ℂ) + r * I)) volume (-R) R :=
      (continuous_const.div (by fun_prop) fun r hz ↦
        hb₀ (by simpa using congrArg Complex.re hz)).intervalIntegrable _ _
    simp_rw [hpoint b hb hb₀, intervalIntegral.integral_add hi' hi, add_re]
    ring
  have hgep := (tendsto_re_vertical h.positive_original_integrable).sub
    (tendsto_re_vertical_pole_pos C ha)
  have hgel := (tendsto_re_vertical h.left_integrable).sub
    (tendsto_re_vertical_pole_neg C (show (-1 / 4 : ℝ) < 0 by norm_num))
  have hp := (hgep.congr fun R ↦ (hseg a ⟨hleft, le_rfl⟩ ha.ne' R).symm).sub
    (hgel.congr fun R ↦ (hseg (-1 / 4) ⟨le_rfl, hleft⟩ (by norm_num) R).symm)
  have hp' := ((tendsto_const_nhds (x := I)).mul hDec)
  have hlimitPlus : Tendsto (fun R ↦ (I * pairContourHorizontal g (-1 / 4) a R).re)
      atTop (𝓝 _) := hp.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [← Complex.sub_re, rectangle_vertical_difference hleft hR hg])
  have hp₀ := Complex.continuous_re.continuousAt.tendsto.comp hp'
  have eqPlus := tendsto_nhds_unique hlimitPlus (by
    simpa only [Function.comp_def, a, mul_zero, zero_re] using hp₀)
  have hm := (tendsto_re_vertical h.right_integrable).sub
    (tendsto_re_vertical h.negative_original_integrable)
  have hm₀ := Complex.continuous_re.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := I)).mul h.negative_decay)
  have hlimitMinus : Tendsto (fun R ↦ (I * pairContourHorizontal fMinus a (1 / 4) R).re)
      atTop (𝓝 _) := hm.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [← Complex.sub_re, rectangle_vertical_difference hσ' hR h.negative_regular])
  have eqMinus := tendsto_nhds_unique hlimitMinus (by
    simpa only [Function.comp_def, a, fMinus, mul_zero, zero_re] using hm₀)
  linarith only [eqPlus, eqMinus]

/-- The separate error majorant before any comparison with `H log H`. -/
@[expose] noncomputable def pairContourMajorant (V H B C₀ C₁ C₂ C₃ C₄ : ℝ) : ℝ :=
  C₀ * pairContourMomentError B H +
    (C₁ * pairContourUnswappedError V H + C₂ * pairContourSwappedError V H) / (4 * Real.pi ^ 2) +
    (C₃ + C₄) / (2 * Real.pi ^ 2)

private theorem re_integral_le_re_integral_sub_tail {f : ℝ → ℂ} {a b C : ℝ}
    (hab : a ≤ b) (hi : Integrable f) (h : ‖∫ r in (Ioc a b)ᶜ, f r‖ ≤ C) :
    |(∫ r : ℝ, f r).re - (∫ r in a..b, f r).re| ≤ C := by
  have he := congrArg Complex.re (integral_add_compl (s := Ioc a b) measurableSet_Ioc hi)
  rw [add_re, ← intervalIntegral.integral_of_le hab] at he
  rw [← he, add_sub_cancel_left]
  exact (Complex.abs_re_le_norm _).trans h

/-- The unabsorbed comparison. The integral of the actual differentiated error is
left as a signed real part. -/
theorem pairContour_comparison_with_majorant {n : ℕ} {H B C₀ C₁ C₂ C₃ C₄ : ℝ}
    (hlog : 0 < Real.log H) (hσ : 2 * pairSigma H ≤ 1 / 4)
    (hm : PairMixedContourData n H B C₀ C₃)
    (hs : PairMainContourData (squareCenter n) H C₁ C₂ C₄) :
    pairCorrelation n H ≤ pairContourResidue H / (2 * Real.pi) +
      (∫ r in pairRatioLower H..pairRatioUpper H,
        pairRatioWeight n H r * pairRatioError H r).re / (2 * Real.pi ^ 2) +
      pairContourMajorant (squareCenter n) H B C₀ C₁ C₂ C₃ C₄ := by
  let a := pairRatioLower H
  let b := pairRatioUpper H
  let F (r : ℝ) := pairRatioWeight n H r * pairContourMoment H r
  let Gplus := pairContourVertical (pairContourIntegrand (squareCenter n) H true) (2 * pairSigma H)
  let Gminus := pairContourVertical
    (pairContourIntegrand (squareCenter n) H false) (2 * pairSigma H)
  let G (r : ℝ) := (Gplus r + Gminus r) / 2
  let E (r : ℝ) := pairRatioWeight n H r * pairRatioError H r
  have hab : a ≤ b := by
    have hM : 0 ≤ pairWidth H := by unfold pairWidth; positivity
    unfold a b pairRatioLower pairRatioUpper
    linarith
  have hGi : Integrable G :=
    (hs.positive_original_integrable.add hs.negative_original_integrable).div_const 2
  have heq (r : ℝ) : F r = G r + E r := by
    unfold F E G Gplus Gminus
    rw [pairContourMoment_eq_main_add_error, mul_add, pairContour_weight_mul_main]
  have hEi : Integrable E := (hm.moment_integrable.sub hGi).congr
    (Eventually.of_forall fun r ↦ by change F r - G r = E r; rw [heq]; ring)
  have hsplit : (∫ r in a..b, F r).re = (∫ r in a..b, G r).re + (∫ r in a..b, E r).re := by
    simp_rw [heq, intervalIntegral.integral_add hGi.intervalIntegrable hEi.intervalIntegrable,
      add_re]
  have hf := (abs_le.mp <| re_integral_le_re_integral_sub_tail hab
    hm.moment_integrable hm.tail_bound).2
  have hg := (abs_le.mp (re_integral_le_re_integral_sub_tail hab hGi hs.main_tail_bound)).1
  have hshift := pairContour_shift (show 0 < 2 * pairSigma H by unfold pairSigma; positivity) hσ hs
  have hG : (∫ r : ℝ, G r).re ≤ Real.pi * pairContourResidue H +
      (C₁ * pairContourUnswappedError (squareCenter n) H +
        C₂ * pairContourSwappedError (squareCenter n) H) / 2 := by
    have h₁ := Complex.re_le_norm
      (∫ r : ℝ, pairContourVertical (pairContourIntegrand (squareCenter n) H true) (-1 / 4) r)
    have h₂ := Complex.re_le_norm
      (∫ r : ℝ, pairContourVertical (pairContourIntegrand (squareCenter n) H false) (1 / 4) r)
    calc
      _ = ((∫ r : ℝ, Gplus r).re + (∫ r : ℝ, Gminus r).re) / 2 := by
        unfold G
        rw [integral_div,
          integral_add hs.positive_original_integrable hs.negative_original_integrable]
        rw [Complex.div_ofNat_re, Complex.add_re]
      _ ≤ _ := by dsimp only [Gplus, Gminus]; linarith only [hshift, h₁, h₂, hs.shifted_bound]
  let R := Real.pi * pairContourResidue H +
    (C₁ * pairContourUnswappedError (squareCenter n) H +
      C₂ * pairContourSwappedError (squareCenter n) H) / 2 + C₃ + C₄ + (∫ r in a..b, E r).re
  have hf' : (∫ r : ℝ, F r).re ≤ R := by
    dsimp only [R]
    linarith only [hf, hg, hG, hsplit]
  have hdiv : (∫ r : ℝ, F r).re / (2 * Real.pi ^ 2) ≤ R / (2 * Real.pi ^ 2) :=
    div_le_div_of_nonneg_right hf' (by positivity)
  have herr := (abs_le.mp hm.moment_error).2
  unfold pairContourMajorant
  calc
    _ ≤ (∫ r : ℝ, F r).re / (2 * Real.pi ^ 2) + C₀ * pairContourMomentError B H := by
      change pairCorrelation n H - (∫ r : ℝ, F r).re / (2 * Real.pi ^ 2) ≤ _ at herr
      linarith only [herr]
    _ ≤ R / (2 * Real.pi ^ 2) + C₀ * pairContourMomentError B H := add_le_add hdiv le_rfl
    _ = _ := by
      change _ = _ + (∫ r in a..b, E r).re / (2 * Real.pi ^ 2) + _
      dsimp only [R]
      field_simp [Real.pi_ne_zero]
      ring

/-- The residue integral is bounded by `H log H` on positive dyadic blocks. -/
theorem pairContourResidue_le {H : ℝ} (hH : 0 < H) :
    pairContourResidue H ≤ H * Real.log H := by
  unfold pairContourResidue
  have h2 : H ≤ 2 * H := by linarith
  have hi : ContinuousOn (fun t : ℝ ↦ Real.log (t / (2 * Real.pi))) (Icc H (2 * H)) :=
    (continuous_id.div_const _).continuousOn.log fun t ht ↦
      (div_pos (hH.trans_le ht.1) (by positivity)).ne'
  calc
    _ ≤ ∫ t in H..2 * H, Real.log H :=
      intervalIntegral.integral_mono_on h2
        (hi.intervalIntegrable_of_Icc h2) (intervalIntegrable_const) (fun t ht ↦ by
          apply Real.log_le_log (div_pos (hH.trans_le ht.1) (by positivity))
          apply (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mpr
          have hp := mul_le_mul_of_nonneg_left Real.pi_gt_three.le hH.le
          nlinarith only [ht.2, hp, hH])
    _ = _ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring

/-- The source-level contour inputs suffice uniformly on all selected bands. -/
theorem eventually_pairRatioComparison_of_contour
    {B C₀ C₁ C₂ C₃ C₄ : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, 1 / 4 ≤ cutoffAverage n → ∀ k : ℕ, pairRange (height n) k →
      ∀ j < k, let H := pairHeight (height n) j
      PairMixedContourData n H B C₀ C₃ ∧ PairMainContourData (squareCenter n) H C₁ C₂ C₄) :
    ∀ᶠ n : ℕ in atTop, 1 / 4 ≤ cutoffAverage n → ∀ k : ℕ, pairRange (height n) k →
      ∀ j < k, PairRatioComparison n (pairHeight (height n) j) := by
  let ε : ℝ := (1 / 6 - 1 / (2 * Real.pi)) / 4
  have hgap : 0 < 1 / 6 - 1 / (2 * Real.pi) := by
    apply sub_pos.mpr
    apply one_div_lt_one_div_of_lt (by norm_num)
    linarith [Real.pi_gt_three]
  have hε : 0 < ε := div_pos hgap (by norm_num)
  filter_upwards [h, eventually_pairContour_scales,
    eventually_pairContour_errors B C₀ C₁ C₂ (C₃ + C₄) hε] with
      n hdata hsc herr hn k hk j hj
  let H := pairHeight (height n) j
  have hT : 0 < height n := by unfold height; positivity
  obtain ⟨hlo, hhi⟩ := pairHeight_bounds hT hk hj
  obtain ⟨hl, _, _, _, _, _⟩ := hsc H hlo hhi
  have hH : 0 < H := pairEdge_pos hT (j + 1)
  have hσ : 2 * pairSigma H ≤ 1 / 4 := by
    unfold pairSigma
    rw [← mul_div_assoc, mul_one, div_le_iff₀ (show 0 < Real.log H by linarith)]
    linarith
  obtain ⟨hm, hs⟩ := hdata hn k hk j hj
  have hc := pairContour_comparison_with_majorant (show 0 < Real.log H by linarith) hσ hm hs
  obtain ⟨h₀, h₁, h₂, h₃⟩ := herr H hlo hhi
  have hmaj : pairContourMajorant (squareCenter n) H B C₀ C₁ C₂ C₃ C₄ ≤ 4 * ε * H := by
    unfold pairContourMajorant
    have hp' : (1 : ℝ) ≤ Real.pi ^ 2 := by
      nlinarith [Real.pi_gt_three, sq_nonneg (Real.pi - 3)]
    have hp : (1 : ℝ) ≤ 2 * Real.pi ^ 2 := by linarith
    have hp₄ : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by linarith
    have hsum := (div_le_div_of_nonneg_right (add_le_add h₁ h₂)
      (show 0 ≤ 4 * Real.pi ^ 2 by positivity)).trans
      (div_le_self (show 0 ≤ ε * H + ε * H by positivity) hp₄)
    have htail := (div_le_div_of_nonneg_right h₃ (show 0 ≤ 2 * Real.pi ^ 2 by positivity)).trans
      (div_le_self (show 0 ≤ ε * H by positivity) hp)
    linarith only [h₀, hsum, htail]
  have hres := div_le_div_of_nonneg_right (pairContourResidue_le hH)
    (show 0 ≤ 2 * Real.pi by positivity)
  have hlog : 1 ≤ Real.log H := by linarith
  have hsmall : 4 * ε * H ≤ (1 / 6 - 1 / (2 * Real.pi)) * (H * Real.log H) := by
    have hh := mul_le_mul_of_nonneg_left hlog (mul_nonneg hgap.le hH.le)
    have he : 4 * ε = 1 / 6 - 1 / (2 * Real.pi) := by dsimp [ε]; ring
    rw [he]
    convert hh using 1 <;> ring
  unfold PairRatioComparison
  calc
    _ ≤ _ := hc
    _ ≤ _ := by
      have he : H * Real.log H / (2 * Real.pi) +
          (1 / 6 - 1 / (2 * Real.pi)) * (H * Real.log H) = H * Real.log H / 6 := by ring
      linarith only [hres, hsmall, hmaj, he]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_pairRatioComparison_of_contour'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_pairRatioComparison_of_contour

/-- info: 'LegendreConjecture.OneSidedZeros.tendsto_pairContourMain_residue' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.tendsto_pairContourMain_residue
