module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-! A growth bound for the Gamma function on the half-plane `1 / 2 ≤ re s`. -/

public section

namespace LegendreConjecture.OneSidedZeros

open MeasureTheory Set

private theorem norm_gamma_le_gamma_re (s : ℂ) (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos (-x)).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.one_re]

/-- Gamma grows at most exponentially in the squared norm on `1 / 2 ≤ re s`. -/
theorem gamma_growth : ∃ A : ℝ, 1 ≤ A ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re →
    ‖Complex.Gamma s‖ ≤ Real.exp (A * (1 + ‖s‖)^2) := by
  refine ⟨1, le_rfl, fun s hs ↦ ?_⟩
  rw [one_mul]
  let n := ⌈s.re⌉₊
  have hs_pos : 0 < s.re := lt_of_lt_of_le (by norm_num) hs
  have hceil : s.re ≤ (n : ℝ) := Nat.le_ceil _
  have hright : s.re ≤ (n : ℝ) + 1 := hceil.trans (le_add_of_nonneg_right zero_le_one)
  have hGamma := Real.convexOn_Gamma.le_on_segment
    (show (1 / 2 : ℝ) ∈ Ioi 0 from by norm_num)
    (mem_Ioi.mpr (by positivity : 0 < (n : ℝ) + 1))
    (show s.re ∈ segment ℝ (1 / 2) ((n : ℝ) + 1) from by
      rw [segment_eq_Icc (hs.trans hright)]
      exact ⟨hs, hright⟩)
  refine (norm_gamma_le_gamma_re s hs_pos).trans (hGamma.trans (max_le ?_ ?_))
  · have hhalf := Real.Gamma_three_div_two_lt_one
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num)] at hhalf
    have hnorm : 0 ≤ ‖s‖ := norm_nonneg s
    calc
      Real.Gamma (1 / 2) ≤ 2 := by linarith
      _ ≤ Real.exp 1 := by simpa only [one_add_one_eq_two] using Real.add_one_le_exp 1
      _ ≤ Real.exp ((1 + ‖s‖) ^ 2) := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖s‖])
  · have hn : (n : ℝ) ≤ 1 + ‖s‖ := calc
      (n : ℝ) ≤ s.re + 1 := (Nat.ceil_lt_add_one hs_pos.le).le
      _ ≤ 1 + ‖s‖ := by linarith [Complex.re_le_norm s]
    rw [Real.Gamma_nat_eq_factorial]
    calc
      (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
      _ ≤ Real.exp (n : ℝ) ^ n :=
        pow_le_pow_left₀ (Nat.cast_nonneg n)
          ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) _
      _ = Real.exp ((n : ℝ) ^ 2) := by rw [← Real.exp_nat_mul, pow_two]
      _ ≤ Real.exp ((1 + ‖s‖) ^ 2) :=
        Real.exp_le_exp.mpr (pow_le_pow_left₀ (Nat.cast_nonneg n) hn _)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.gamma_growth' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.gamma_growth
