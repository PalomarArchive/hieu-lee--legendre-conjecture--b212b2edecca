module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
import all LegendreConjecture.ZetaUnitCount
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Polynomial growth of the Riemann zeta function in a strip to the left of the pole. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Complex Set

private theorem alternatingZeta_eq_on_strip {s : ℂ} (hlo : -(1 / 2 : ℝ) < s.re)
    (hhi : s.re < 1) : alternatingZeta s = multiplier s * riemannZeta s := by
  let U := {w : ℂ | -(1 / 2 : ℝ) < w.re} ∩ {w : ℂ | w.re < 1}
  have hU : Convex ℝ U := (convex_halfSpace_re_gt _).inter (convex_halfSpace_re_lt 1)
  have hf : AnalyticOnNhd ℂ alternatingZeta U :=
    fun w hw ↦ analytic_alternatingZeta hw.1
  have hg : AnalyticOnNhd ℂ (fun w ↦ multiplier w * riemannZeta w) U := by
    intro w hw
    have hne : w ≠ 1 := by
      rintro rfl
      simpa using hw.2
    exact (analytic_multiplier w).mul (analyticOn_riemannZeta w (by simpa using hne))
  exact hf.eqOn_of_preconnected_of_eventuallyEq hg hU.isPreconnected
    (show (1 / 2 + I : ℂ) ∈ U by norm_num [U])
    (alternatingZeta_near (by norm_num) (by norm_num)) (show s ∈ U from ⟨hlo, hhi⟩)

private theorem norm_multiplier_lower {s : ℂ} (hs : s.re ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ ‖multiplier s‖ := by
  have hpow : ‖2 * (2 : ℂ) ^ (-s)‖ = (2 : ℝ) ^ (1 - s.re) := by
    rw [norm_mul, Complex.norm_two, ← ofReal_ofNat,
      norm_cpow_eq_rpow_re_of_pos (by norm_num), neg_re, sub_eq_add_neg,
      Real.rpow_add (by norm_num), Real.rpow_one]
  have hsqrt : (5 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have hlarge := hsqrt.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
    (show 1 / 2 ≤ 1 - s.re by linarith))
  have hreverse := norm_sub_norm_le (2 * (2 : ℂ) ^ (-s)) (1 : ℂ)
  rw [norm_one, hpow, norm_sub_rev] at hreverse
  rw [multiplier, norm_mul, Complex.norm_two]
  linarith

/-- The Riemann zeta function has uniform quadratic growth on `-1/4 ≤ Re s ≤ 1/2`. -/
theorem zeta_strip_growth : ∃ K : ℝ, 1 ≤ K ∧ ∀ s : ℂ,
    -(1 / 4 : ℝ) ≤ s.re → s.re ≤ 1 / 2 → ‖riemannZeta s‖ ≤ K * (1 + ‖s‖)^2 := by
  let B : ℝ := ∑' k, majorant k
  have hB : 0 ≤ B := tsum_nonneg fun k ↦ by unfold majorant; positivity
  refine ⟨2 * (1 + B), by linarith, ?_⟩
  intro s hlo hhi
  have hsq : 1 ≤ (1 + ‖s‖)^2 := by nlinarith [norm_nonneg s]
  have hbound := alternatingZeta_bound (s := s) (by linarith)
  rw [alternatingZeta_eq_on_strip (by linarith) (by linarith), norm_mul] at hbound
  change ‖multiplier s‖ * ‖riemannZeta s‖ ≤ 1 + (1 + ‖s‖)^2 * B at hbound
  have hscaled := (mul_le_mul_of_nonneg_right (norm_multiplier_lower hhi)
    (norm_nonneg (riemannZeta s))).trans hbound
  calc
    ‖riemannZeta s‖ ≤ 2 * (1 + (1 + ‖s‖)^2 * B) := by linarith
    _ ≤ 2 * (1 + B) * (1 + ‖s‖)^2 := by linarith

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.zeta_strip_growth' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.zeta_strip_growth
