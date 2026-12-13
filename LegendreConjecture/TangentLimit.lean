module

public import LegendreConjecture.ZetaCircles
import LegendreConjecture.TangentGeometry
import LegendreConjecture.LogTransformDecay
import LegendreConjecture.ExpandingIntegral
import all LegendreConjecture.TangentIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass from tangent circles to the vertical line by rapid decay and dominated convergence. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Metric
open scoped Topology Real ContDiff

private theorem tangent_mem {R : ℝ} (hr : 0 < R) (u : ℝ) :
    tangentPoint R u ∈ sphere (2 - (R : ℂ)) R := by
  rw [tangentPoint_eq_circleMap]
  exact circleMap_mem_sphere _ hr.le _

private theorem tangent_left {R : ℝ} (hr : 0 < R) (u : ℝ) : (tangentPoint R u).re ≤ 2 := by
  have h := Complex.re_le_norm (tangentPoint R u - (2 - R))
  rw [← dist_eq_norm, mem_sphere.mp (tangent_mem hr u)] at h
  simp only [Complex.sub_re, Complex.re_ofNat, Complex.ofReal_re] at h
  linarith

private theorem continuous_zetaIntegrand {F : ℝ → ℝ} (hf : Continuous F)
    (hc : HasCompactSupport F) {z : ℂ} (hz : ¬ zetaSingular z) :
    ContinuousAt (zetaIntegrand F) z :=
  (analytic_neg_zeta_logDeriv hz).continuousAt.mul (analytic_logTransform hf hc z).continuousAt

private theorem continuous_vertical {F : ℝ → ℝ} (hf : Continuous F)
    (hc : HasCompactSupport F) (u : ℝ) :
    ContinuousAt (zetaIntegrand F) (verticalPointTwo u) := by
  apply continuous_zetaIntegrand hf hc
  have hr : (verticalPointTwo u).re = 2 := by simp [verticalPointTwo]
  rintro (h | h)
  · rw [h, Complex.one_re] at hr
    norm_num at hr
  · exact riemannZeta_ne_zero_of_one_lt_re (by linarith : 1 < (verticalPointTwo u).re) h

theorem tangent_limit {F : ℝ → ℝ} (hf : ContDiff ℝ ∞ F) (hc : HasCompactSupport F)
    (hs : ∀ y, y ≤ 0 → F y = 0) {R : ℕ → ℝ} (hr : Tendsto R atTop atTop)
    (hclear : ∀ᶠ j in atTop, clearCircle (R j)) {D : ℝ} (hd : 0 < D) {k : ℕ}
    (hb : ∀ᶠ j in atTop, ∀ z ∈ sphere (2 - (R j : ℂ)) (R j),
      ‖-deriv riemannZeta z / riemannZeta z‖ ≤ D * (1 + ‖z - 2‖) ^ k) :
    Tendsto (fun j ↦ circularValue F (R j)) atTop
      (𝓝 (∫ u : ℝ, zetaIntegrand F (verticalPointTwo u))) := by
  let f (j : ℕ) (u : ℝ) := tangentPhase (R j) u * zetaIntegrand F (tangentPoint (R j) u)
  have hcont (j : ℕ) (hj : clearCircle (R j)) :
      ContinuousOn (zetaIntegrand F) (sphere (2 - (R j : ℂ)) (R j)) :=
    fun z hz ↦ (continuous_zetaIntegrand hf.continuous hc (hj.2 z hz)).continuousWithinAt
  obtain ⟨C,hC,hdec⟩ := logTransform_decay hf hc hs (k+2)
  refine Tendsto.congr' (f₁ := fun j ↦ ∫ u in -(R j / 2)..R j / 2, f j u)
    (hclear.mono fun j hj ↦ (tangent_integral _ hj.1 (hcont j hj)).symm)
    (expanding_integral hr (hclear.mono fun j hj ↦ tangent_integrable _ hj.1 (hcont j hj))
      ?_ (mul_pos hd hC) ?_)
  · intro u
    have h1 : Tendsto (fun j ↦ tangentPhase (R j) u) atTop (𝓝 1) :=
      (tangent_phase_limit u).comp hr
    have h2 : Tendsto (fun j ↦ tangentPoint (R j) u) atTop (𝓝 (verticalPointTwo u)) :=
      (tangent_point_limit u).comp hr
    simpa only [one_mul, Function.comp_apply, f] using
      h1.mul ((continuous_vertical hf.continuous hc u).tendsto.comp h2)
  filter_upwards [hclear,hb] with j hj hb'
  intro u hu
  let z := tangentPoint (R j) u
  have hzu : |u| ≤ ‖z - 2‖ := by
    unfold z tangentPoint
    rw [add_sub_cancel_left]
    exact tangent_chord hj.1 hu
  have hdec' := hdec z (tangent_left hj.1 u)
  have hbz := hb' z (tangent_mem hj.1 u)
  have hphase : ‖tangentPhase (R j) u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  change ‖tangentPhase (R j) u * (-deriv riemannZeta z / riemannZeta z * logTransform F z)‖ ≤ _
  rw [norm_mul, hphase, one_mul, norm_mul, le_div_iff₀ (by positivity)]
  calc
    _ ≤ D * (1 + ‖z - 2‖)^k * ‖logTransform F z‖ * (1 + ‖z - 2‖)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hbz (norm_nonneg _))
        (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hzu) _) (by positivity)
        (by positivity)
    _ = D * ((1 + ‖z - 2‖)^(k+2) * ‖logTransform F z‖) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hdec' hd.le

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.tangent_limit' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.tangent_limit
