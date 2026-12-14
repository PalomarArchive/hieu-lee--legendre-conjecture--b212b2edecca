module

public import LegendreConjecture.PairRatioKernel
public import LegendreConjecture.PairTransfer

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The averaged logarithmic-derivative error criterion

The contour comparison is an external input from the argument around
Gou–Wang–Xu (5.10). The norm transfer uses only its real-part inequality and
the stated L¹ estimate for the differentiated error.
-/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter MeasureTheory Set Real

/-- The left endpoint of the retained error integral. -/
@[expose] noncomputable def pairRatioLower (H : ℝ) : ℝ := -2 * pairWidth H

/-- The right endpoint of the retained error integral. -/
@[expose] noncomputable def pairRatioUpper (H : ℝ) : ℝ := 2 * pairWidth H

/-- The external comparison after retaining the local error and bounding the
contour remainder by the gap between (H\log H/(2\pi)) and (H\log H/6). -/
@[expose] def PairRatioComparison (n : ℕ) (H : ℝ) : Prop :=
  pairCorrelation n H ≤ H * log H / 6 +
    (∫ r in pairRatioLower H..pairRatioUpper H,
      pairRatioWeight n H r * pairRatioError H r).re / (2 * π ^ 2)

/-- The sufficient L¹ estimate for the actual logarithmic-derivative error. -/
@[expose] def PairRatioL1Bound (H : ℝ) : Prop :=
  IntervalIntegrable (pairRatioError H) volume (pairRatioLower H) (pairRatioUpper H) ∧
    (∫ r in pairRatioLower H..pairRatioUpper H, ‖pairRatioError H r‖) ≤ H * log H / 20

/-- On blocks to the right of the critical line, RH supplies the integrability
required by the numerical L¹ estimate. -/
theorem pairRatioL1Bound_of_le (rh : RiemannHypothesis) {H : ℝ} (hH : 0 < H)
    (hlog : 0 < log H) (hσ : pairSigma H < 1 / 2)
    (h : (∫ r in pairRatioLower H..pairRatioUpper H, ‖pairRatioError H r‖) ≤
      H * log H / 20) : PairRatioL1Bound H :=
  ⟨intervalIntegrable_pairRatioError rh hH hlog hσ _ _, h⟩

/-- A real-part estimate with a bounded complex weight and an integrable error. -/
theorem re_integral_mul_le_of_norm_le {a b C : ℝ} {f E : ℝ → ℂ}
    (hab : a ≤ b) (hf : Continuous f) (hE : IntervalIntegrable E volume a b)
    (hbound : ∀ r ∈ Icc a b, ‖f r‖ ≤ C) :
    (∫ r in a..b, f r * E r).re ≤ C * ∫ r in a..b, ‖E r‖ := by
  have hbound' : ∀ᵐ r ∂volume.restrict (Ioc a b), ‖f r‖ ≤ C :=
    (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr ↦
      hbound r (Ioc_subset_Icc_self hr))
  have hi : IntervalIntegrable (fun r ↦ f r * E r) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (hE.1.bdd_mul hf.aestronglyMeasurable hbound')
  calc
    _ ≤ ‖∫ r in a..b, f r * E r‖ := Complex.re_le_norm _
    _ ≤ ∫ r in a..b, ‖f r * E r‖ := intervalIntegral.norm_integral_le_integral_norm hab
    _ ≤ ∫ r in a..b, C * ‖E r‖ :=
      intervalIntegral.integral_mono_on hab hi.norm (hE.norm.const_mul C) (fun r hr ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hbound r hr) (norm_nonneg _))
    _ = _ := intervalIntegral.integral_const_mul _ _

private theorem pairRatio_constant : (1 / 6 : ℝ) + 58 / (40 * π ^ 2) < 1 / π := by
  have hπsq : (3.14 : ℝ) ^ 2 < π ^ 2 := by
    exact pow_lt_pow_left₀ pi_gt_d2 (by norm_num) (by decide)
  apply lt_of_le_of_lt (b := 1 / 6 + 58 / (40 * (3.14 : ℝ) ^ 2))
  · apply add_le_add_right
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (mul_le_mul_of_nonneg_left hπsq.le (by norm_num))
  apply lt_of_lt_of_le (b := 1 / (3.15 : ℝ))
  · norm_num
  exact one_div_le_one_div_of_le pi_pos pi_lt_d2.le

/-- One block satisfies the required correlation bound given the two analytic inputs
and the contour kernel bound. -/
theorem pairCorrelation_le_of_ratios {n : ℕ} {H : ℝ} (hH : 0 < H) (hM : 0 < pairWidth H)
    (hweight : ∀ r : ℝ, ‖pairRatioWeight n H r‖ ≤ 58)
    (hcontour : PairRatioComparison n H) (herror : PairRatioL1Bound H) :
    pairCorrelation n H ≤ H * log H / π := by
  have hlog : 0 < log H :=
    pos_of_mul_pos_right hM (show 0 ≤ 8 * π by positivity)
  have hab : pairRatioLower H ≤ pairRatioUpper H := by
    unfold pairRatioLower pairRatioUpper
    linarith
  have hb := re_integral_mul_le_of_norm_le hab (continuous_pairRatioWeight n hM.le)
    herror.1 (fun r _ ↦ hweight r)
  calc
    _ ≤ _ := hcontour
    _ ≤ H * log H / 6 + (58 * (H * log H / 20)) / (2 * π ^ 2) := by
      apply add_le_add_right
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact hb.trans (mul_le_mul_of_nonneg_left herror.2 (by norm_num))
    _ = H * log H * (1 / 6 + 58 / (40 * π ^ 2)) := by ring
    _ ≤ H * log H * (1 / π) :=
      mul_le_mul_of_nonneg_left pairRatio_constant.le (mul_nonneg hH.le hlog.le)
    _ = _ := by ring

/-- Only blocks in a retained dyadic range at the selected square centers need
the external comparison and the averaged error bound. -/
theorem eventually_pair_height_bound_of_ratios
    (h : ∀ᶠ n : ℕ in atTop, 1 / 4 ≤ cutoffAverage n →
      ∃ k : ℕ, pairRange (height n) k ∧ ∀ j < k,
        PairRatioComparison n (pairHeight (height n) j) ∧
          PairRatioL1Bound (pairHeight (height n) j)) :
    ∀ᶠ n : ℕ in atTop, 1 / 4 ≤ cutoffAverage n →
      ∃ k : ℕ, pairRange (height n) k ∧ ∀ j < k,
        pairCorrelation n (pairHeight (height n) j) ≤
          pairHeight (height n) j * log (pairHeight (height n) j) / π := by
  filter_upwards [h, eventually_norm_pairRatioWeight_le] with n hn hweights hq
  obtain ⟨k, hk, hblock⟩ := hn hq
  have hT : 0 < height n := by unfold height; positivity
  refine ⟨k, hk, fun j hj ↦ ?_⟩
  obtain ⟨hM, _, hw⟩ := hweights _ (pairHeight_bounds hT hk hj).1
  exact pairCorrelation_le_of_ratios (pairEdge_pos hT (j + 1)) hM hw
    (hblock j hj).1 (hblock j hj).2

/-- Under RH, the comparison and the actual averaged error imply eventual Legendre. -/
theorem eventually_legendre_of_pair_ratios (rh : RiemannHypothesis)
    (h : ∀ᶠ n : ℕ in atTop, 1 / 4 ≤ cutoffAverage n →
      ∃ k : ℕ, pairRange (height n) k ∧ ∀ j < k,
        PairRatioComparison n (pairHeight (height n) j) ∧
          PairRatioL1Bound (pairHeight (height n) j)) : EventuallyLegendre :=
  eventually_legendre_of_pair_height_bound rh (eventually_pair_height_bound_of_ratios h)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_legendre_of_pair_ratios' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_legendre_of_pair_ratios
