module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The limiting phase and point, and the finite chord bound, for the tangent scaling. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter
open scoped Topology

/-- The phase approaches one as the radius grows with the tangent coordinate fixed. -/
theorem tangent_phase_limit (u : ℝ) :
    Tendsto (fun R : ℝ ↦ Complex.exp (↑(-2 * Real.pi * u / R) * Complex.I)) atTop (𝓝 1) := by
  have h := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (-2 * Real.pi * u)
  simpa only [div_eq_mul_inv, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero] using
    (h.ofReal.mul_const Complex.I).cexp

/-- The rescaled point approaches the vertical tangent line. -/
theorem tangent_point_limit (u : ℝ) :
    Tendsto (fun R : ℝ ↦ (2 : ℂ) + R * (Complex.exp (↑(-2 * Real.pi * u / R) * Complex.I) - 1))
      atTop (𝓝 (2 - (2 * Real.pi * u : ℝ) * Complex.I)) := by
  let c : ℂ := ↑(-2 * Real.pi * u : ℝ) * Complex.I
  have hderiv : HasDerivAt (fun z : ℂ ↦ Complex.exp (z * c)) c 0 := by
    simpa only [zero_mul, Complex.exp_zero, one_mul] using
      (hasDerivAt_mul_const (x := (0 : ℂ)) c).cexp
  have hslope : Tendsto (fun z : ℂ ↦ z⁻¹ * (Complex.exp (z * c) - 1)) (𝓝[≠] 0) (𝓝 c) := by
    simpa only [zero_add, zero_mul, Complex.exp_zero, smul_eq_mul] using hderiv.tendsto_slope_zero
  have hinv : Tendsto (fun R : ℝ ↦ ((R : ℂ)⁻¹)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [Complex.ofReal_inv, Complex.ofReal_zero] using
        (tendsto_inv_atTop_zero (𝕜 := ℝ)).ofReal
    · filter_upwards [eventually_ne_atTop (0 : ℝ)] with R hR
      simpa using hR
  have hphase (R : ℝ) : (R : ℂ)⁻¹ * c = ↑(-2 * Real.pi * u / R) * Complex.I := by
    dsimp only [c]
    rw [Complex.ofReal_div, div_eq_mul_inv]
    ring
  have hlimit := (hslope.comp hinv).const_add (2 : ℂ)
  simp only [Function.comp_def, inv_inv, hphase] at hlimit
  simpa only [c, neg_mul, Complex.ofReal_neg, sub_eq_add_neg] using hlimit

/-- Over the principal half-turn, the scaled chord controls the tangent coordinate. -/
theorem tangent_chord {R u : ℝ} (hr : 0 < R) (hu : |u| ≤ R / 2) :
    |u| ≤ ‖(R : ℂ) * (Complex.exp (↑(-2 * Real.pi * u / R) * Complex.I) - 1)‖ := by
  let x : ℝ := (-2 * Real.pi * u / R) / 2
  have habs : |x| = Real.pi * |u| / R := by
    rw [show x = -(Real.pi * u / R) by dsimp [x]; ring,
      abs_neg, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hr]
  have hx : |x| ≤ Real.pi / 2 := by
    rw [habs, div_le_iff₀ hr]
    calc
      Real.pi * |u| ≤ Real.pi * (R / 2) := mul_le_mul_of_nonneg_left hu Real.pi_pos.le
      _ = Real.pi / 2 * R := by ring
  have hsin := Real.mul_abs_le_abs_sin hx
  have hscale : R * (2 * (2 / Real.pi * |x|)) = 4 * |u| := by
    rw [habs]
    field_simp [hr.ne', Real.pi_ne_zero]
    ring
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, mul_comm _ Complex.I,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul (2 : ℝ) (Real.sin x),
    abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  calc
    |u| ≤ 4 * |u| := le_mul_of_one_le_left (abs_nonneg u) Nat.one_le_ofNat
    _ = R * (2 * (2 / Real.pi * |x|)) := hscale.symm
    _ ≤ R * (2 * |Real.sin x|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsin zero_le_two) hr.le

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.tangent_phase_limit' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.tangent_phase_limit

/-- info: 'LegendreConjecture.OneSidedZeros.tangent_point_limit' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.tangent_point_limit

/-- info: 'LegendreConjecture.OneSidedZeros.tangent_chord' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.tangent_chord
