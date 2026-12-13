module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Circle integration in the parameter measured along the tangent at `2`. -/

public section

namespace LegendreConjecture.OneSidedZeros

open scoped Real

/-- The angular phase for the circle tangent at `2`. -/
@[expose] noncomputable def tangentPhase (R u : ℝ) : ℂ :=
  Complex.exp (↑(-2 * π * u / R) * Complex.I)

/-- The point on the circle tangent at `2` in the rescaled parameter `u`. -/
@[expose] noncomputable def tangentPoint (R u : ℝ) : ℂ :=
  2 + (R : ℂ) * (tangentPhase R u - 1)

private theorem tangentPoint_eq_circleMap (R u : ℝ) :
    tangentPoint R u = circleMap (2 - (R : ℂ)) R (-2 * π * u / R) := by
  simp only [tangentPoint, tangentPhase, circleMap, mul_sub, mul_one]
  ring

/-- Continuity on the circle gives integrability in the tangent parameter. -/
theorem tangent_integrable (f : ℂ → ℂ) {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn f (Metric.sphere (2 - (R : ℂ)) R)) :
    IntervalIntegrable (fun u ↦ tangentPhase R u * f (tangentPoint R u))
      MeasureTheory.volume (-(R / 2)) (R / 2) := by
  have hangle : Continuous (fun u : ℝ ↦ -2 * π * u / R) := by fun_prop
  have hphase : Continuous (tangentPhase R) := by
    change Continuous (fun u ↦ tangentPhase R u)
    simpa only [Function.comp_def, circleMap_zero, Complex.ofReal_one, one_mul, tangentPhase] using
      (continuous_circleMap 0 1).comp hangle
  have hpoint : Continuous (tangentPoint R) := by
    change Continuous (fun u ↦ tangentPoint R u)
    simpa only [Function.comp_def, tangentPoint_eq_circleMap] using
      (continuous_circleMap (2 - (R : ℂ)) R).comp hangle
  have hf : Continuous (fun u ↦ f (tangentPoint R u)) :=
    hc.comp_continuous hpoint fun u ↦ by
      rw [tangentPoint_eq_circleMap]
      exact circleMap_mem_sphere _ hR.le _
  exact (hphase.mul hf).intervalIntegrable _ _

/-- Rewrite a normalized circle integral using the centered tangent parameter. -/
theorem tangent_integral (f : ℂ → ℂ) {R : ℝ} (hR : 0 < R)
    (hc : ContinuousOn f (Metric.sphere (2 - (R : ℂ)) R)) :
    (∮ z in C(2 - (R : ℂ), R), f z) / (2 * π * Complex.I) =
      ∫ u in -(R / 2)..R / 2, tangentPhase R u * f (tangentPoint R u) := by
  let c : ℂ := 2 - (R : ℂ)
  let g : ℝ → ℂ := fun θ ↦ circleMap 0 1 θ * f (circleMap c R θ)
  have hg : Function.Periodic g (2 * π) :=
    (periodic_circleMap 0 1).mul ((periodic_circleMap c R).comp f)
  have hg_cont : Continuous g :=
    (continuous_circleMap 0 1).mul
      (hc.comp_continuous (continuous_circleMap c R) (circleMap_mem_sphere c hR.le))
  have hshift : (∫ θ in (0 : ℝ)..2 * π, g θ) = ∫ θ in -π..π, g θ := by
    simpa only [zero_add, show -π + 2 * π = π by ring] using
      hg.intervalIntegral_add_eq 0 (-π)
  let a : ℝ := -2 * π / R
  have hπ : π ≠ 0 := Real.pi_pos.ne'
  have ha : a ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hπ) hR.ne'
  have hleft : a * (-(R / 2)) = π := by dsimp [a]; field_simp
  have hright : a * (R / 2) = -π := by dsimp [a]; field_simp
  have hscale : -a⁻¹ = R / (2 * π) := by
    simp only [a, neg_mul, neg_div, inv_neg, inv_div, neg_neg]
  have hsub : (∫ u in -(R / 2)..R / 2, tangentPhase R u * f (tangentPoint R u)) =
      (R / (2 * π)) • ∫ θ in -π..π, g θ := by
    calc
      _ = ∫ u in -(R / 2)..R / 2, g (a * u) := by
        apply intervalIntegral.integral_congr
        intro u _
        have hθ : a * u = -2 * π * u / R := by dsimp [a]; ring
        simp only [g, hθ, tangentPoint_eq_circleMap, c, circleMap_zero, Complex.ofReal_one,
          one_mul, tangentPhase]
      _ = _ := by
        rw [intervalIntegral.integral_comp_mul_left g ha, hleft, hright,
          intervalIntegral.integral_symm (-π) π, smul_neg, ← neg_smul, hscale]
  have hcircle : (∮ z in C(c, R), f z) =
      ((R : ℂ) * Complex.I) * ∫ θ in (0 : ℝ)..2 * π, g θ := by
    have hint : IntervalIntegrable g MeasureTheory.volume 0 (2 * π) :=
      hg_cont.intervalIntegrable _ _
    calc
      _ = ∫ θ in (0 : ℝ)..2 * π, ((R : ℂ) * Complex.I) • g θ := by
        unfold circleIntegral
        apply intervalIntegral.integral_congr
        intro θ _
        simp only [deriv_circleMap, smul_eq_mul, g, circleMap_zero, Complex.ofReal_one, one_mul]
        ac_rfl
      _ = _ := by
        simpa only [smul_eq_mul] using hint.integral_smul ((R : ℂ) * Complex.I)
  change (∮ z in C(c, R), f z) / (2 * π * Complex.I) = _
  rw [hcircle, hsub, hshift, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  have hπC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hπ
  field_simp [Complex.I_ne_zero]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.tangent_integrable' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.tangent_integrable

/-- info: 'LegendreConjecture.OneSidedZeros.tangent_integral' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.tangent_integral
