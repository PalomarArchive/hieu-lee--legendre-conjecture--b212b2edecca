module

public import LegendreConjecture.ZetaZeroWindow
import LegendreConjecture.ZetaDifference
import LegendreConjecture.ZetaDifferenceSum
import LegendreConjecture.ZetaCenterBound
import LegendreConjecture.JensenZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A local zeta zero count by second differences and Jensen's formula. -/

public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Complex Filter Set Metric
open scoped Topology

private def alternatingZeta (s : ℂ) := 1 + ∑' k : ℕ, powerDifference k s

private def multiplier (s : ℂ) := 2 * (1 - 2 * (2 : ℂ) ^ (-s))

private def majorant (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))

private theorem summable_majorant : Summable majorant := by
  have h := Real.summable_nat_rpow.mpr (by norm_num : -(3/2 : ℝ) < -1)
  change Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)))
  simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).2 h

private theorem analytic_neg_power {a : ℂ} (ha : a ≠ 0) (s : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ a ^ (-w)) s := by
  apply Differentiable.analyticAt
  exact differentiable_id.neg.const_cpow (.inl ha)

private theorem analytic_multiplier (s : ℂ) : AnalyticAt ℂ multiplier s := by
  exact analyticAt_const.mul (analyticAt_const.sub
    (analyticAt_const.mul (analytic_neg_power (by norm_num : (2 : ℂ) ≠ 0) s)))

private theorem analytic_alternatingZeta {s : ℂ} (hs : -(1 / 2 : ℝ) < s.re) :
    AnalyticAt ℂ alternatingZeta s := by
  let U := {w : ℂ | -(1 / 2 : ℝ) < w.re} ∩ {w : ℂ | ‖w‖ < ‖s‖ + 1}
  have hu : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)
  have hmem : s ∈ U := ⟨hs, lt_add_one ‖s‖⟩
  have hd (k : ℕ) : DifferentiableOn ℂ (powerDifference k) U := by
    intro w _
    have hn (j : ℕ) (hj : 0 < j) : 2 * (k : ℂ) + j ≠ 0 := by
      exact_mod_cast (by omega : 2 * k + j ≠ 0)
    have h1 := analytic_neg_power (by simpa using hn 1 (by decide) :
      2 * (k : ℂ) + 1 ≠ 0) w
    have h2 := analytic_neg_power (by simpa using hn 2 (by decide) :
      2 * (k : ℂ) + 2 ≠ 0) w
    have h3 := analytic_neg_power (by simpa using hn 3 (by decide) :
      2 * (k : ℂ) + 3 ≠ 0) w
    exact ((h1.sub (analyticAt_const.mul h2)).add h3).differentiableAt.differentiableWithinAt
  have hsum := Complex.differentiableOn_tsum_of_summable_norm
    (summable_majorant.mul_left ((1 + (‖s‖ + 1)) ^ 2)) hd hu (by
      intro k w hw
      refine (norm_powerDifference_le k (le_of_lt hw.1)).trans ?_
      unfold majorant
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (le_of_lt hw.2)) _) (by positivity))
  exact analyticAt_const.add (hsum.analyticOnNhd hu s hmem)

private theorem alternatingZeta_eq {s : ℂ} (hs : 1 < s.re) :
    alternatingZeta s = multiplier s * riemannZeta s :=
  zeta_difference_sum hs

private theorem alternatingZeta_near {s : ℂ} (hs : 0 < s.re) (him : 0 < s.im) :
    alternatingZeta =ᶠ[𝓝 s] (fun w ↦ multiplier w * riemannZeta w) := by
  let U := {w : ℂ | 0 < w.re} ∩ {w : ℂ | 0 < w.im}
  have hu : IsOpen U := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_const continuous_im)
  have hc : Convex ℝ U := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)
  have hf : AnalyticOnNhd ℂ alternatingZeta U :=
    fun w hw ↦ analytic_alternatingZeta (lt_trans (by norm_num) hw.1)
  have hg : AnalyticOnNhd ℂ (fun w ↦ multiplier w * riemannZeta w) U := by
    intro w hw
    have hne : w ≠ 1 := by
      rintro rfl
      have h := hw.2
      simp at h
    exact (analytic_multiplier w).mul (analyticOn_riemannZeta w (by simpa using hne))
  have he : EqOn alternatingZeta (fun w ↦ multiplier w * riemannZeta w) U := by
    apply hf.eqOn_of_preconnected_of_eventuallyEq hg hc.isPreconnected
      (show (2 + I : ℂ) ∈ U by norm_num [U])
    filter_upwards [continuous_re.continuousAt.eventually
      (lt_mem_nhds (by norm_num : 1 < (2 + I : ℂ).re))] with w hw
    exact alternatingZeta_eq hw
  exact Filter.eventuallyEq_of_mem (hu.mem_nhds ⟨hs, him⟩) fun _ hw ↦ he hw

private theorem alternatingZeta_bound {s : ℂ} (hs : -(1 / 2 : ℝ) ≤ s.re) :
    ‖alternatingZeta s‖ ≤ 1 + (1 + ‖s‖)^2 * ∑' k, majorant k := by
  have h := summable_majorant.mul_left ((1 + ‖s‖) ^ 2)
  refine (norm_add_le _ _).trans ?_
  rw [norm_one, ← tsum_mul_left]
  have hb : ∀ k, ‖powerDifference k s‖ ≤ (1 + ‖s‖) ^ 2 * majorant k :=
    fun k ↦ norm_powerDifference_le k hs
  have hn := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb h
  exact add_le_add le_rfl ((norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hb h))

private theorem zeta_strip {s : ℂ} (hz : riemannZeta s = 0) (hi : 0 < s.im) :
    0 < s.re ∧ s.re < 1 := by
  refine ⟨?_, lt_of_not_ge fun h ↦ riemannZeta_ne_zero_of_one_le_re h hz⟩
  by_contra! h
  obtain ⟨n, rfl⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos h).mp hz
  simp at hi

private theorem zeta_disk_bound (t : ℝ) (S : Finset ℂ)
    (hS : ∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.im ∧ |z.im - t| ≤ 1) :
    (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ)) ≤
      Real.log (2 * (1 + ∑' k, majorant k) * (|t| + 10)^2) /
        Real.log ((13 / 3) / (17 / 4)) := by
  let c : ℂ := 4 + t * I
  have hcre : c.re = 4 := by simp [c]
  have hcim : c.im = t := by simp [c]
  let B : ℝ := ∑' k, majorant k
  let M := (1 + B) * (|t| + 10)^2
  have hB : 0 ≤ B := tsum_nonneg fun k ↦ by unfold majorant; positivity
  have ht : 1 ≤ (|t| + 10)^2 := by nlinarith [abs_nonneg t]
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 1 + B) ht
  have hc : 1 / 2 ≤ ‖alternatingZeta c‖ := by
    rw [alternatingZeta_eq (by linarith : 1 < c.re)]
    exact zeta_center_lower hcre
  have hfc : alternatingZeta c ≠ 0 := norm_pos_iff.mp (by linarith)
  have hdisk (z : ℂ) (hz : z ∈ closedBall c (13 / 3)) : -(1 / 2 : ℝ) < z.re := by
    have h := (abs_re_le_norm (z - c)).trans (show ‖z - c‖ ≤ 13 / 3 by
      simpa only [mem_closedBall, dist_eq_norm] using hz)
    rw [sub_re, hcre, abs_le] at h
    linarith
  have hb (z : ℂ) (hz : z ∈ sphere c (13 / 3)) : ‖alternatingZeta z‖ ≤ M := by
    have hzc : ‖z - c‖ = 13 / 3 := by simpa only [mem_sphere, dist_eq_norm] using hz
    have hcn : ‖c‖ ≤ 4 + |t| := by
      apply (norm_add_le (4 : ℂ) (t * I)).trans
      simp
    have hzn : 1 + ‖z‖ ≤ |t| + 10 := by linarith [norm_le_norm_sub_add z c]
    refine (alternatingZeta_bound (hdisk z (sphere_subset_closedBall hz)).le).trans ?_
    change 1 + _ * B ≤ _
    unfold M
    rw [add_mul, one_mul, mul_comm B]
    exact add_le_add ht (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hzn 2) hB)
  have hs (z : ℂ) (hz : z ∈ S) : z ∈ closedBall c (17 / 4) := by
    obtain ⟨h0, hi, hv⟩ := hS z hz
    obtain ⟨hlo,hhi⟩ := zeta_strip h0 hi
    rw [mem_closedBall, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by norm_num),
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sub_re, sub_im, hcre, hcim]
    have hv2 := pow_le_pow_left₀ (abs_nonneg _) hv 2
    rw [sq_abs] at hv2
    nlinarith
  have hh := jensen_zeta_count (f := alternatingZeta) (g := multiplier) (c := c)
    (r := 17 / 4) (R := 13 / 3) S (by norm_num) (by norm_num) hM
    (fun z hz ↦ analytic_alternatingZeta (hdisk z hz)) hfc hb hs
    (by intro z hz; have h := (hS z hz).2.1; rintro rfl; simp at h)
    (fun z _ ↦ analytic_multiplier z)
    (fun z hz ↦ alternatingZeta_near (zeta_strip (hS z hz).1 (hS z hz).2.1).1 (hS z hz).2.1)
  apply hh.trans
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  have hpos : 0 < M := by linarith
  apply Real.log_le_log (div_pos hpos (norm_pos_iff.mpr hfc))
  exact (div_le_div_of_nonneg_left hpos.le (by norm_num) hc).trans_eq (by unfold M B; ring)

/-- Every unit strip of positive zeta zeros has logarithmic mass. Multiplicities
are analytic orders, and the estimate is uniform in the real center. -/
theorem zeta_unit_count :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (t : ℝ) (S : Finset ℂ),
      (∀ z ∈ S, riemannZeta z = 0 ∧ 0 < z.im ∧ |z.im - t| ≤ 1) →
      (∑ z ∈ S, (analyticOrderNatAt riemannZeta z : ℝ)) ≤ C * Real.log (|t| + 10) := by
  let A : ℝ := 2 * (1 + ∑' k, majorant k)
  let D := Real.log ((13 / 3) / (17 / 4))
  have ha : 1 ≤ A := by
    have : 0 ≤ ∑' k, majorant k := tsum_nonneg fun k ↦ by unfold majorant; positivity
    unfold A; linarith
  have hd : 0 < D := Real.log_pos (by norm_num)
  refine ⟨max 1 ((Real.log A + 2) / D), le_max_left _ _, ?_⟩
  intro t S hS
  have ht : 1 ≤ Real.log (|t| + 10) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_three, abs_nonneg t]
  apply (zeta_disk_bound t S hS).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans ht))
  change Real.log (A * (|t| + 10)^2) / D ≤ _
  rw [Real.log_mul (by linarith : A ≠ 0) (by positivity), Real.log_pow, div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hd.le
  push_cast
  nlinarith [Real.log_nonneg ha]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.zeta_unit_count' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.zeta_unit_count
