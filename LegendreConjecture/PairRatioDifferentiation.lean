module

public import LegendreConjecture.PairDerivative

import LegendreConjecture.ZetaHalfPlane
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith


/-! Differentiation of the dyadic zeta-ratios integral in Gou–Wang–Xu (5.2). -/

public section

namespace LegendreConjecture.OneSidedZeros

open Complex Filter MeasureTheory Metric Set
open scoped Topology

private theorem hasDerivAt_intervalIntegral_of_continuousOn {a b : ℝ} (hab : a ≤ b)
    {s : Set ℂ} (hs : IsOpen s) {x : ℂ} (hx : x ∈ s) {F F' : ℂ → ℝ → ℂ}
    (hc : ContinuousOn (Function.uncurry F) (s ×ˢ Icc a b))
    (hc' : ContinuousOn (Function.uncurry F') (s ×ˢ Icc a b))
    (hF : ∀ y ∈ s, ∀ t ∈ Icc a b, HasDerivAt (fun w ↦ F w t) (F' y t) y) :
    HasDerivAt (fun w ↦ ∫ t in a..b, F w t) (∫ t in a..b, F' x t) x := by
  let L := ContinuousLinearMap.smulRightL ℂ ℂ ℂ (1 : ℂ →L[ℂ] ℂ)
  have he : EqOn (fun y : ℂ × ℝ ↦ fderiv ℂ (fun w ↦ F w y.2) y.1)
      (fun y ↦ L (F' y.1 y.2)) (s ×ˢ Icc a b) := by
    rintro ⟨y, t⟩ ⟨hy, ht⟩
    exact (hF y hy t ht).hasFDerivAt.fderiv
  have hcL : ContinuousOn (fun y : ℂ × ℝ ↦ fderiv ℂ (fun w ↦ F w y.2) y.1)
      (s ×ˢ Icc a b) := (L.continuous.comp_continuousOn hc').congr he
  have hi := hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (hs.mem_nhds hx) isCompact_Icc (s := Ioc a b) measurableSet_Ioc
    (measure_Ioc_lt_top (μ := volume) (a := a) (b := b)).ne Ioc_subset_Icc_self hc
    (fun t ht y hy ↦ (hF y hy t ht).differentiableAt.differentiableWithinAt) hcL
  simp only [intervalIntegral.integral_of_le hab]
  convert hi.hasDerivAt using 1
  rw [show (∫ t in Ioc a b, fderiv ℂ (fun w ↦ F w t) x) 1 =
      ∫ t in Ioc a b, (fderiv ℂ (fun w ↦ F w t) x) 1 from ContinuousLinearMap.integral_apply ?_ _]
  · apply setIntegral_congr_fun measurableSet_Ioc
    intro t ht
    change F' x t = (fderiv ℂ (fun w ↦ F w t) x) 1
    rw [(hF x hx t (Ioc_subset_Icc_self ht)).hasFDerivAt.fderiv]
    simp
  · have hcF : ContinuousOn (fun t ↦ fderiv ℂ (fun w ↦ F w t) x) (Icc a b) :=
      hcL.comp (f := fun t ↦ (x, t)) (by fun_prop) (fun _ ht ↦ ⟨hx, ht⟩)
    exact hcF.integrableOn_of_subset_isCompact isCompact_Icc
      measurableSet_Ioc Ioc_subset_Icc_self (measure_Ioc_lt_top (μ := volume)).ne

/-- The first unshifted zeta argument of the dyadic ratios integral. -/
@[expose] noncomputable def pairRatioPlus (H t : ℝ) : ℂ :=
  (1 / 2 + pairSigma H : ℝ) + t * I

/-- The second unshifted zeta argument of the dyadic ratios integral. -/
@[expose] noncomputable def pairRatioMinus (H r t : ℝ) : ℂ :=
  (1 / 2 + pairSigma H : ℝ) - t * I + r * I

/-- The integral of the undifferentiated ratio in Gou–Wang–Xu (5.2). -/
@[expose] noncomputable def pairZetaRatioIntegral (H r : ℝ) (u v : ℂ) : ℂ :=
  ∫ t in H..2 * H,
    (riemannZeta (pairRatioPlus H t + u) / riemannZeta (pairRatioPlus H t)) *
    (riemannZeta (pairRatioMinus H r t + v) / riemannZeta (pairRatioMinus H r t))

/-- The shifts for which the real part of the translated numerator stays below one. -/
@[expose] def pairNumeratorRegion (d : ℝ) : Set ℂ := {w | d + w.re < 1}

theorem isOpen_pairNumeratorRegion (d : ℝ) : IsOpen (pairNumeratorRegion d) :=
  isOpen_lt (continuous_const.add Complex.continuous_re) continuous_const

private theorem zeta_ne_one_of_re_lt {z : ℂ} (hz : z.re < 1) : z ≠ 1 := by
  intro h
  simp [h] at hz

private theorem continuousOn_weighted_zeta {d : ℝ} {K : Set ℝ}
    {b c : ℝ → ℂ} (hc : ContinuousOn c K) (hb : Continuous b)
    (hbre : ∀ t, (b t).re = d) (hd : d < 1)
    (hn : ∀ t, riemannZeta (b t) ≠ 0) {g : ℂ → ℂ}
    (hg : ∀ z, z.re < 1 → ContinuousAt g z) :
    ContinuousOn (fun p : ℂ × ℝ ↦ c p.2 * (g (b p.2 + p.1) / riemannZeta (b p.2)))
      (pairNumeratorRegion d ×ˢ K) := by
  intro ⟨w, t⟩ ⟨hw, ht⟩
  have hre : (b t + w).re < 1 := by simpa [pairNumeratorRegion, add_re, hbre] using hw
  have hb₀ : (b t).re < 1 := by rwa [hbre]
  have hg' : ContinuousAt (fun p : ℂ × ℝ ↦ g (b p.2 + p.1)) (w, t) :=
    (hg _ hre).comp' (f := fun p : ℂ × ℝ ↦ b p.2 + p.1)
      ((hb.comp continuous_snd).add continuous_fst).continuousAt
  have hz' : ContinuousAt (fun p : ℂ × ℝ ↦ riemannZeta (b p.2)) (w, t) :=
    (differentiableAt_riemannZeta (zeta_ne_one_of_re_lt hb₀)).continuousAt.comp'
      (f := fun p : ℂ × ℝ ↦ b p.2) (hb.comp continuous_snd).continuousAt
  have hz : ContinuousAt (fun p : ℂ × ℝ ↦ g (b p.2 + p.1) / riemannZeta (b p.2)) (w, t) :=
    hg'.div hz' (hn t)
  have hweight : ContinuousWithinAt (fun p : ℂ × ℝ ↦ c p.2)
      (pairNumeratorRegion d ×ˢ K) (w, t) :=
    (hc t ht).comp (f := fun p : ℂ × ℝ ↦ p.2) continuous_snd.continuousWithinAt
      (fun _ hx ↦ hx.2)
  exact hweight.mul hz.continuousWithinAt

private theorem analyticAt_zeta_of_re_lt {z : ℂ} (hz : z.re < 1) :
    AnalyticAt ℂ riemannZeta z :=
  analyticOn_riemannZeta z (by simpa using zeta_ne_one_of_re_lt hz)

private theorem hasDerivAt_weighted_zeta_integral (rh : RiemannHypothesis) {d a A : ℝ}
    (hab : a ≤ A) (hd₀ : 1 / 2 < d) (hd₁ : d < 1) {b c : ℝ → ℂ}
    (hc : ContinuousOn c (Icc a A)) (hb : Continuous b) (hbre : ∀ t, (b t).re = d)
    {u : ℂ} (hu : u ∈ pairNumeratorRegion d) :
    HasDerivAt (fun w ↦ ∫ t in a..A, c t * (riemannZeta (b t + w) / riemannZeta (b t)))
      (∫ t in a..A, c t * (deriv riemannZeta (b t + u) / riemannZeta (b t))) u := by
  have hn (t : ℝ) : riemannZeta (b t) ≠ 0 :=
    zetaZeroFree_of_riemannHypothesis rh _ (by rwa [hbre])
  apply hasDerivAt_intervalIntegral_of_continuousOn hab (isOpen_pairNumeratorRegion d) hu
  · exact continuousOn_weighted_zeta hc hb hbre hd₁ hn fun _ h ↦
      (analyticAt_zeta_of_re_lt h).continuousAt
  · exact continuousOn_weighted_zeta hc hb hbre hd₁ hn fun _ h ↦
      (analyticAt_zeta_of_re_lt h).deriv.continuousAt
  · intro w hw t _
    have hre : (b t + w).re < 1 := by simpa [pairNumeratorRegion, add_re, hbre] using hw
    exact (((analyticAt_zeta_of_re_lt hre).differentiableAt.hasDerivAt.comp w
      ((hasDerivAt_id w).const_add (b t))).div_const _).const_mul (c t) |>.congr_deriv (by simp)

private theorem ratioPlus_re (H t : ℝ) : (pairRatioPlus H t).re = 1 / 2 + pairSigma H := by
  simp [pairRatioPlus]

private theorem ratioMinus_re (H r t : ℝ) :
    (pairRatioMinus H r t).re = 1 / 2 + pairSigma H := by
  simp [pairRatioMinus]

private theorem hasDerivAt_pairZetaRatioIntegral_right (rh : RiemannHypothesis)
    {H r : ℝ} (hH : 0 < H) (hσ₀ : 0 < pairSigma H) (hσ₁ : pairSigma H < 1 / 2)
    {u v : ℂ} (hu : u ∈ pairNumeratorRegion (1 / 2 + pairSigma H))
    (hv : v ∈ pairNumeratorRegion (1 / 2 + pairSigma H)) :
    HasDerivAt (pairZetaRatioIntegral H r u)
      (∫ t in H..2 * H,
        (riemannZeta (pairRatioPlus H t + u) / riemannZeta (pairRatioPlus H t)) *
        (deriv riemannZeta (pairRatioMinus H r t + v) / riemannZeta (pairRatioMinus H r t))) v := by
  have hb : Continuous (pairRatioMinus H r) := by unfold pairRatioMinus; fun_prop
  have ha : Continuous (pairRatioPlus H) := by unfold pairRatioPlus; fun_prop
  have h₀ : 1 / 2 < 1 / 2 + pairSigma H := by linarith
  have h₁ : 1 / 2 + pairSigma H < 1 := by linarith
  have hc : Continuous (fun t ↦
      riemannZeta (pairRatioPlus H t + u) / riemannZeta (pairRatioPlus H t)) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ContinuousAt.div ?_ ?_
      (zetaZeroFree_of_riemannHypothesis rh _ (by rwa [ratioPlus_re]))
    · refine (analyticAt_zeta_of_re_lt ?_).continuousAt.comp'
        (ha.add continuous_const).continuousAt
      simpa [pairNumeratorRegion, add_re, ratioPlus_re] using hu
    · exact (analyticAt_zeta_of_re_lt (by rwa [ratioPlus_re])).continuousAt.comp' ha.continuousAt
  exact hasDerivAt_weighted_zeta_integral rh (by linarith : H ≤ 2 * H) h₀ h₁ hc.continuousOn hb
    (ratioMinus_re H r) hv

private theorem hasDerivAt_pairZetaRatioIntegral_partial (rh : RiemannHypothesis)
    {H r : ℝ} (hH : 0 < H) (hσ₀ : 0 < pairSigma H) (hσ₁ : pairSigma H < 1 / 2)
    {u : ℂ} (hu : u ∈ pairNumeratorRegion (1 / 2 + pairSigma H)) :
    HasDerivAt (fun w ↦ deriv (pairZetaRatioIntegral H r w) 0)
      (∫ t in H..2 * H, logDeriv riemannZeta (pairRatioMinus H r t) *
        (deriv riemannZeta (pairRatioPlus H t + u) / riemannZeta (pairRatioPlus H t))) u := by
  have ha : Continuous (pairRatioPlus H) := by unfold pairRatioPlus; fun_prop
  have hb : Continuous (pairRatioMinus H r) := by unfold pairRatioMinus; fun_prop
  have h₀ : 1 / 2 < 1 / 2 + pairSigma H := by linarith
  have h₁ : 1 / 2 + pairSigma H < 1 := by linarith
  have hv : (0 : ℂ) ∈ pairNumeratorRegion (1 / 2 + pairSigma H) := by
    simpa [pairNumeratorRegion] using h₁
  have hc : Continuous (fun t ↦ logDeriv riemannZeta (pairRatioMinus H r t)) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hz := analyticAt_zeta_of_re_lt (z := pairRatioMinus H r t) (by rwa [ratioMinus_re])
    have hlog := hz.deriv.div hz
      (zetaZeroFree_of_riemannHypothesis rh _ (by rwa [ratioMinus_re]))
    exact hlog.continuousAt.comp' hb.continuousAt
  have hh := hasDerivAt_weighted_zeta_integral rh (by linarith : H ≤ 2 * H)
    h₀ h₁ hc.continuousOn ha (ratioPlus_re H) hu
  apply hh.congr_of_eventuallyEq
  filter_upwards [(isOpen_pairNumeratorRegion _).mem_nhds hu] with w hw
  rw [(hasDerivAt_pairZetaRatioIntegral_right rh hH hσ₀ hσ₁ hw hv).deriv]
  simp only [add_zero, logDeriv_apply, mul_comm]

/-- Differentiating the actual ratios integral gives the logarithmic-derivative correlation. -/
theorem mixedDeriv_pairZetaRatioIntegral (rh : RiemannHypothesis)
    {H r : ℝ} (hH : 0 < H) (hσ₀ : 0 < pairSigma H) (hσ₁ : pairSigma H < 1 / 2) :
    deriv (fun u ↦ deriv (pairZetaRatioIntegral H r u) 0) 0 =
      ∫ t in H..2 * H, pairZetaIntegrand H r t := by
  have hz : (0 : ℂ) ∈ pairNumeratorRegion (1 / 2 + pairSigma H) := by
    simp [pairNumeratorRegion]
    linarith
  simpa only [add_zero, pairZetaIntegrand, pairRatioPlus, pairRatioMinus, logDeriv_apply, mul_comm]
    using (hasDerivAt_pairZetaRatioIntegral_partial rh (r := r) hH hσ₀ hσ₁ hz).deriv

theorem closedBall_subset_pairNumeratorRegion {H R : ℝ} (hR : pairSigma H + R < 1 / 2) :
    closedBall (0 : ℂ) R ⊆ pairNumeratorRegion (1 / 2 + pairSigma H) := by
  intro u hu
  have hnorm : ‖u‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hu
  change _ + u.re < 1
  linarith [Complex.re_le_norm u]

/-- The second numerator slice is holomorphic throughout the region below the zeta pole. -/
theorem analyticOnNhd_pairZetaRatioIntegral_right (rh : RiemannHypothesis)
    {H r : ℝ} (hH : 0 < H) (hσ₀ : 0 < pairSigma H) (hσ₁ : pairSigma H < 1 / 2)
    {u : ℂ} (hu : u ∈ pairNumeratorRegion (1 / 2 + pairSigma H)) :
    AnalyticOnNhd ℂ (pairZetaRatioIntegral H r u) (pairNumeratorRegion (1 / 2 + pairSigma H)) := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_pairNumeratorRegion _)
  intro v hv
  exact (hasDerivAt_pairZetaRatioIntegral_right rh (r := r) hH hσ₀ hσ₁ hu hv).differentiableAt
    |>.differentiableWithinAt

/-- The two slices used by the mixed Cauchy estimate are holomorphic on the numerator disks. -/
theorem analyticOnNhd_pairZetaRatioIntegral (rh : RiemannHypothesis)
    {H r R : ℝ} (hH : 0 < H) (hσ₀ : 0 < pairSigma H) (hR₀ : 0 < R)
    (hR : pairSigma H + R < 1 / 2) :
    (∀ u ∈ closedBall (0 : ℂ) R, AnalyticOnNhd ℂ (pairZetaRatioIntegral H r u) (closedBall 0 R)) ∧
    AnalyticOnNhd ℂ (fun u ↦ deriv (pairZetaRatioIntegral H r u) 0) (closedBall 0 R) := by
  have hσ₁ : pairSigma H < 1 / 2 := by linarith
  have h := closedBall_subset_pairNumeratorRegion hR
  refine ⟨fun u hu ↦ ?_, ?_⟩
  · exact (analyticOnNhd_pairZetaRatioIntegral_right rh (r := r) hH hσ₀ hσ₁ (h hu)).mono h
  · refine (DifferentiableOn.analyticOnNhd ?_ (isOpen_pairNumeratorRegion _)).mono h
    intro u hu
    exact (hasDerivAt_pairZetaRatioIntegral_partial rh (r := r) hH hσ₀ hσ₁ hu).differentiableAt
      |>.differentiableWithinAt

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.mixedDeriv_pairZetaRatioIntegral' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.mixedDeriv_pairZetaRatioIntegral
