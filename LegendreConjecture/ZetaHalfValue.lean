module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
import all LegendreConjecture.ZetaUnitCount
import all LegendreConjecture.ZetaStripGrowth
import LegendreConjecture.ZetaDifference
import Mathlib.Analysis.Convex.Deriv

/-! Nonvanishing of the Riemann zeta function at the real midpoint of the critical strip. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Complex Set

private theorem convexOn_neg_half_rpow :
    ConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) := by
  refine convexOn_of_deriv2_nonneg' (convex_Ioi _) ?_ ?_ ?_
  · intro x hx
    exact (Real.hasDerivAt_rpow_const (.inl (ne_of_gt hx))).differentiableAt.differentiableWithinAt
  · rw [Real.deriv_rpow_const']
    intro x hx
    have hd := Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ) - 1) (.inl (ne_of_gt hx))
    exact (hd.const_mul _).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : 0 ≤ x := le_of_lt hx
    rw [Function.iterate_succ_apply', Function.iterate_one, Real.deriv_rpow_const',
      deriv_const_mul_field, Real.deriv_rpow_const]
    exact mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.rpow_nonneg hx' _))

private theorem powerDifference_half_re_nonneg (k : ℕ) :
    0 ≤ (powerDifference k (1 / 2)).re := by
  have hpow (j : ℝ) (hj : 0 < j) :
      (2 * (k : ℂ) + (j : ℂ)) ^ (-(1 / 2 : ℂ)) =
        (((2 * (k : ℝ) + j) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) := by
    rw [ofReal_cpow (by positivity)]
    push_cast
    rfl
  have h := convexOn_neg_half_rpow.2
    (mem_Ioi.mpr (by positivity : 0 < 2 * (k : ℝ) + 1))
    (mem_Ioi.mpr (by positivity : 0 < 2 * (k : ℝ) + 3))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1 / 2 * (2 * (k : ℝ) + 1) + 1 / 2 * (2 * (k : ℝ) + 3) =
    2 * (k : ℝ) + 2 by ring] at h
  have h₁ := hpow 1 (by norm_num)
  have h₂ := hpow 2 (by norm_num)
  have h₃ := hpow 3 (by norm_num)
  simp only [ofReal_one] at h₁
  simp only [ofReal_ofNat] at h₂ h₃
  rw [powerDifference, h₁, h₂, h₃]
  norm_num [mul_re]
  linarith

/-- The midpoint of the critical strip is not a zero of the Riemann zeta function. -/
theorem zeta_half_ne_zero : riemannZeta (1 / 2) ≠ 0 := by
  have hs : Summable (fun k ↦ powerDifference k (1 / 2)) :=
    (summable_majorant.mul_left ((1 + ‖(1 / 2 : ℂ)‖) ^ 2)).of_norm_bounded
      (fun k ↦ norm_powerDifference_le k (by norm_num))
  have hpos : 0 < (alternatingZeta (1 / 2)).re := by
    rw [alternatingZeta, add_re, one_re, re_tsum hs]
    exact add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg powerDifference_half_re_nonneg)
  intro hz
  rw [alternatingZeta_eq_on_strip (s := 1 / 2) (by norm_num) (by norm_num), hz,
    mul_zero, zero_re] at hpos
  exact (lt_irrefl 0) hpos

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.zeta_half_ne_zero' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.zeta_half_ne_zero
