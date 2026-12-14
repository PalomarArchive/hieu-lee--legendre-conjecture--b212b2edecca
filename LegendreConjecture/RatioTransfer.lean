module

public import LegendreConjecture.PairContour
public import LegendreConjecture.PairEulerDerivative

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Eventual Legendre from the source-level contour and uniform ratios estimates. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter MeasureTheory Metric Set

/-- Under RH and the model identification, the qualitative ratios hypothesis gives
the required averaged error on every sufficiently large dyadic block. -/
theorem eventually_pairRatioL1Bound_of_uniform_ratios (rh : RiemannHypothesis)
    {main : ℝ → ℝ → ℂ → ℂ → ℂ} (hmain : PairRatioMainTermAnalysis main)
    (hsize : PairRatioUniformError main) :
    ∀ᶠ H : ℝ in atTop, PairRatioL1Bound H := by
  have hR₀ : 0 < pairNumeratorRadius := by norm_num [pairNumeratorRadius]
  have hgap : 0 < 1 / 2 - pairNumeratorRadius := by norm_num [pairNumeratorRadius]
  let ε : ℝ := pairNumeratorRadius ^ 2 / (640 * Real.pi)
  have hε : 0 < ε := by dsimp [ε]; positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ), hmain, hsize ε hε,
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop (1 / (1 / 2 - pairNumeratorRadius)))]
    with H hH hM hS hlog
  have hlog₀ : 0 < Real.log H := (one_div_pos.mpr hgap).trans hlog
  have hσ₀ : 0 < pairSigma H := one_div_pos.mpr hlog₀
  have hR : pairSigma H + pairNumeratorRadius < 1 / 2 := by
    have h := (div_lt_iff₀ hgap).mp hlog
    have hσ : 1 / Real.log H < 1 / 2 - pairNumeratorRadius :=
      (div_lt_iff₀ hlog₀).mpr (by rwa [mul_comm])
    unfold pairSigma
    linarith
  have hσ₁ : pairSigma H < 1 / 2 := by linarith
  have hu : pairRatioUpper H = 16 * Real.pi * Real.log H := by
    unfold pairRatioUpper pairWidth
    ring
  have hl : pairRatioLower H = -pairRatioUpper H := by
    unfold pairRatioLower pairRatioUpper
    ring
  have hab : pairRatioLower H ≤ pairRatioUpper H := by
    rw [hl, hu]
    exact neg_le_self (by positivity)
  have hi := intervalIntegrable_pairRatioError rh hH hlog₀ hσ₁
    (pairRatioLower H) (pairRatioUpper H)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ _ in pairRatioLower H..pairRatioUpper H, ε * H / pairNumeratorRadius ^ 2 := by
      apply intervalIntegral.integral_mono_on hab hi.norm intervalIntegrable_const
      intro r hr
      have hr' : |r| ≤ 16 * Real.pi * Real.log H := by
        apply abs_le.mpr
        simpa only [mem_Icc, hl, hu] using hr
      obtain ⟨he, hm, hU, hA⟩ := hM r hr'
      have hm' := mixedDeriv_pairRatioMainTerm rh hσ₀ he hU hA
        (mixedDeriv_pairRatioUnswapped hσ₀)
      exact norm_pairRatioError_le_of_cauchy rh hH hσ₀ hR₀ hR hm hm' fun u hu v hv ↦
        hS r hr' u (sphere_subset_closedBall hu) v (sphere_subset_closedBall hv)
    _ = H * Real.log H / 20 := by
      rw [intervalIntegral.integral_const]
      simp only [smul_eq_mul, hl, hu, ε]
      field_simp [hR₀.ne', Real.pi_ne_zero]
      ring

/-- Under RH, the contour data and uniform ratios estimate imply eventual Legendre. -/
theorem eventually_legendre_of_uniform_ratios (rh : RiemannHypothesis)
    {B C₀ C₁ C₂ C₃ C₄ : ℝ}
    (hcontour : ∀ᶠ n : ℕ in atTop, 1 / 4 ≤ cutoffAverage n → ∀ k : ℕ, pairRange (height n) k →
      ∀ j < k, let H := pairHeight (height n) j
      PairMixedContourData n H B C₀ C₃ ∧ PairMainContourData (squareCenter n) H C₁ C₂ C₄)
    {main : ℝ → ℝ → ℂ → ℂ → ℂ} (hmain : PairRatioMainTermAnalysis main)
    (hsize : PairRatioUniformError main) : EventuallyLegendre := by
  apply eventually_legendre_of_pair_ratios rh
  have hcomparison := eventually_pairRatioComparison_of_contour hcontour
  have herror := eventually_pairContour_height_floor
    (eventually_pairRatioL1Bound_of_uniform_ratios rh hmain hsize)
  filter_upwards [hcomparison, herror, eventually_pair_scales] with n hc he hs hn
  have hT : 0 < height n :=
    show 0 < (n : ℝ) + 2 from add_pos_of_nonneg_of_pos (Nat.cast_nonneg n) zero_lt_two
  obtain ⟨k, hk⟩ := exists_pairRange hT hs.1
  exact ⟨k, hk, fun j hj ↦ ⟨hc hn k hk j hj, he _ (pairHeight_bounds hT hk hj).1⟩⟩

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_pairRatioL1Bound_of_uniform_ratios' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_pairRatioL1Bound_of_uniform_ratios

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_legendre_of_uniform_ratios'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_legendre_of_uniform_ratios
