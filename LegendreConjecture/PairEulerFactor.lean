module

public import LegendreConjecture.PairDerivative

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The single-prime ratio factor for the unswapped main term. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Complex

/-- The normalized difference of the inverse prime powers in the ratio factor. -/
@[expose] noncomputable def ratioFactor (z u : ℂ) (p : Nat.Primes) : ℂ :=
  let x : ℂ := (p : ℕ)
  (x ^ (-(1 + z + u)) - x ^ (-(1 + z))) / (1 - x ^ (-(1 + z + u)))

/-- The negative of the derivative of the ratio factor at zero shift. -/
@[expose] noncomputable def ratioSlope (z : ℂ) (p : Nat.Primes) : ℂ :=
  (Real.log (p : ℕ) : ℂ) / ((p : ℕ) ^ (1 + z) - 1)

private theorem ratioPrime_two_le (p : Nat.Primes) : (2 : ℝ) ≤ (p : ℕ) := by
  exact_mod_cast p.property.two_le

private theorem norm_ratioInvPow_le {x : ℝ} (hx : 2 ≤ x) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(x : ℂ) ^ (-(1 + s))‖ ≤ 1 / x := by
  rw [norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x), neg_re, add_re, one_re,
    one_div, ← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)

private theorem norm_ratioFactorDen_ge {x : ℝ} (hx : 2 ≤ x) {s : ℂ} (hs : 0 ≤ s.re) :
    (1 / 2 : ℝ) ≤ ‖1 - (x : ℂ) ^ (-(1 + s))‖ := by
  have hpow := (norm_ratioInvPow_le hx hs).trans
    (one_div_le_one_div_of_le (by norm_num) hx)
  have hden := norm_sub_norm_le (1 : ℂ) ((x : ℂ) ^ (-(1 + s)))
  rw [norm_one] at hden
  linarith

private theorem norm_ratioSlopeDen_ge {x : ℝ} (hx : 2 ≤ x) {z : ℂ} (hz : 0 ≤ z.re) :
    x / 2 ≤ ‖(x : ℂ) ^ (1 + z) - 1‖ := by
  have hpow : x ≤ ‖(x : ℂ) ^ (1 + z)‖ := by
    rw [norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < x), add_re, one_re]
    calc
      x = x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hden := norm_sub_norm_le ((x : ℂ) ^ (1 + z)) 1
  rw [norm_one] at hden
  linarith

private theorem hasDerivAt_ratioInvPow {x : ℝ} (hx : 0 < x) (z u : ℂ) :
    HasDerivAt (fun w : ℂ ↦ (x : ℂ) ^ (-(1 + z + w)))
      (-((x : ℂ) ^ (-(1 + z + u)) * (Real.log x : ℂ))) u := by
  have h := ((hasDerivAt_id u).const_add (1 + z)).neg
  simpa only [id_eq, Pi.neg_apply, mul_neg, mul_one, ← ofReal_log hx.le] using
    h.const_cpow (c := (x : ℂ)) (Or.inl (ofReal_ne_zero.mpr hx.ne'))

theorem ratioFactor_bounds {z u : ℂ} (hz : 0 < z.re) (hu : ‖u‖ < z.re) (p : Nat.Primes) :
    ‖ratioFactor z u p‖ ≤ 4 / (p : ℕ) ∧
      DifferentiableAt ℂ (fun w ↦ ratioFactor z w p) u := by
  let x : ℝ := (p : ℕ)
  have h₂ : 2 ≤ x := ratioPrime_two_le p
  have hx : 0 < x := by linarith
  have hs : 0 ≤ (z + u).re := by
    rw [add_re]
    linarith [neg_abs_le u.re, abs_re_le_norm u]
  have hp := hasDerivAt_ratioInvPow hx z u
  have hden : (1 / 2 : ℝ) ≤ ‖1 - (x : ℂ) ^ (-(1 + z + u))‖ := by
    simpa only [add_assoc] using norm_ratioFactorDen_ge h₂ hs
  refine ⟨?_, (hp.differentiableAt.sub_const _).div (hp.differentiableAt.const_sub 1)
    (norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hden))⟩
  have hnum : ‖(x : ℂ) ^ (-(1 + z + u)) - (x : ℂ) ^ (-(1 + z))‖ ≤ 2 / x := by
    have hu' : ‖(x : ℂ) ^ (-(1 + z + u))‖ ≤ 1 / x := by
      simpa only [add_assoc] using norm_ratioInvPow_le h₂ hs
    calc
      _ ≤ _ := norm_sub_le _ _
      _ ≤ 1 / x + 1 / x := add_le_add hu' (norm_ratioInvPow_le h₂ hz.le)
      _ = _ := by ring
  change ‖((x : ℂ) ^ (-(1 + z + u)) - (x : ℂ) ^ (-(1 + z))) /
    (1 - (x : ℂ) ^ (-(1 + z + u)))‖ ≤ 4 / x
  rw [norm_div]
  calc
    _ ≤ (2 / x) / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num) hden
    _ = _ := by ring

theorem ratioFactor_zero (z : ℂ) (p : Nat.Primes) : ratioFactor z 0 p = 0 := by
  simp [ratioFactor]

theorem ratioFactor_slope {z : ℂ} (hz : 0 < z.re) (p : Nat.Primes) :
    HasDerivAt (fun u ↦ ratioFactor z u p) (-ratioSlope z p) 0 := by
  let x : ℝ := (p : ℕ)
  have h₂ : 2 ≤ x := ratioPrime_two_le p
  have hx : 0 < x := by linarith
  have hp := hasDerivAt_ratioInvPow hx z 0
  have hden : 1 - (x : ℂ) ^ (-(1 + z + 0)) ≠ 0 := by
    rw [add_zero]
    exact norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
      (norm_ratioFactorDen_ge h₂ hz.le))
  have hderiv := (hp.sub_const ((x : ℂ) ^ (-(1 + z)))).fun_div (hp.const_sub 1) hden
  simp only [add_zero, sub_self, zero_mul, sub_zero] at hderiv
  change HasDerivAt _ (-((Real.log x : ℂ) / ((x : ℂ) ^ (1 + z) - 1))) 0
  convert hderiv using 1
  · rfl
  · have hxz : (x : ℂ) ^ (1 + z) ≠ 0 :=
      cpow_ne_zero_iff.mpr (Or.inl (ofReal_ne_zero.mpr hx.ne'))
    have hxz' : (x : ℂ) ^ (1 + z) - 1 ≠ 0 := norm_pos_iff.mp
      ((by positivity : 0 < x / 2).trans_le (norm_ratioSlopeDen_ge h₂ hz.le))
    rw [add_zero] at hden
    rw [cpow_neg] at hden ⊢
    field_simp [hxz, hxz', hden]

theorem ratioSlope_bound {z : ℂ} (hz : 0 < z.re) (p : Nat.Primes) :
    ‖ratioSlope z p‖ ≤ 8 / ((p : ℕ) : ℝ) ^ (3 / 4 : ℝ) := by
  let x : ℝ := (p : ℕ)
  have h₂ : 2 ≤ x := ratioPrime_two_le p
  have hx : 0 < x := by linarith
  have hlog : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
    convert Real.log_le_rpow_div hx.le (by norm_num : (0 : ℝ) < 1 / 4) using 1
    ring
  change ‖(Real.log x : ℂ) / ((x : ℂ) ^ (1 + z) - 1)‖ ≤ 8 / x ^ (3 / 4 : ℝ)
  rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith))]
  calc
    _ ≤ (4 * x ^ (1 / 4 : ℝ)) / (x / 2) :=
      div_le_div₀ (by positivity) hlog (by positivity) (norm_ratioSlopeDen_ge h₂ hz.le)
    _ = _ := by
      apply (div_eq_div_iff (by positivity) (by positivity)).mpr
      rw [mul_assoc, ← Real.rpow_add hx]
      norm_num [Real.rpow_one]
      ring

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.ratioFactor_slope' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.ratioFactor_slope
