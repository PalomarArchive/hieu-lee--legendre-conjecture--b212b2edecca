module

public import Mathlib.Analysis.Analytic.Order
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The trivial zeros of the Riemann zeta function are simple. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Complex Filter
open scoped Real Topology

theorem trivial_multiplicity (k : ℕ) :
    analyticOrderNatAt riemannZeta (-2 * ((k : ℂ) + 1)) = 1 := by
  let s : ℂ := 1 + 2 * ((k : ℂ) + 1)
  let reflect (z : ℂ) := 1 - z
  let cosFactor (z : ℂ) := cos (π * z / 2)
  let regularFactor (z : ℂ) := 2 * (2 * (π : ℂ)) ^ (-z) * Gamma z * riemannZeta z
  have hs : 1 < s.re := by
    simpa [s, mul_re] using (show (0 : ℝ) < 2 * ((k : ℝ) + 1) by positivity)
  have hreflect : reflect s = -2 * ((k : ℂ) + 1) := by
    dsimp [reflect, s]
    ring
  have hnear : ∀ᶠ z in 𝓝 s, 1 < z.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds hs
  have hnotPole {z : ℂ} (hz : 1 < z.re) (n : ℕ) : z ≠ -(n : ℂ) := by
    intro heq
    rw [heq] at hz
    exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n)))
      (zero_lt_one.trans (by simpa using hz))
  have hneOne {z : ℂ} (hz : 1 < z.re) : z ≠ 1 := by
    rintro rfl
    simp at hz
  have hfunctional : riemannZeta ∘ reflect =ᶠ[𝓝 s] fun z ↦ regularFactor z * cosFactor z := by
    filter_upwards [hnear] with z hz
    dsimp [reflect, regularFactor, cosFactor]
    rw [riemannZeta_one_sub (hnotPole hz) (hneOne hz)]
    ring
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hbase : (2 * (π : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hpi
  have hpow : AnalyticAt ℂ (fun z : ℂ ↦ (2 * (π : ℂ)) ^ (-z)) s := by
    simp only [cpow_def_of_ne_zero hbase]
    fun_prop
  have hGamma : AnalyticAt ℂ Gamma s :=
    DifferentiableOn.analyticAt
      (fun z hz ↦ (differentiableAt_Gamma z (hnotPole hz)).differentiableWithinAt) hnear
  have hregular : AnalyticAt ℂ regularFactor s :=
    ((analyticAt_const.mul hpow).mul hGamma).mul
      (analyticOn_riemannZeta s (by simpa using hneOne hs))
  have hregular_ne : regularFactor s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (cpow_ne_zero_iff.mpr (Or.inl hbase)))
      (Gamma_ne_zero_of_re_pos (zero_lt_one.trans hs))) (riemannZeta_ne_zero_of_one_lt_re hs)
  have hcos_zero : cosFactor s = 0 := by
    have heq := hfunctional.self_of_nhds
    change riemannZeta (reflect s) = regularFactor s * cosFactor s at heq
    rw [hreflect, riemannZeta_neg_two_mul_nat_add_one] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_left hregular_ne
  have hsin_ne : sin (π * s / 2) ≠ 0 := by
    intro hsin
    have hidentity := sin_sq_add_cos_sq (x := (π : ℂ) * s / 2)
    change cos (π * s / 2) = 0 at hcos_zero
    simp [hsin, hcos_zero] at hidentity
  have hcos_analytic : AnalyticAt ℂ cosFactor s := by
    unfold cosFactor
    fun_prop
  have hcos_order : analyticOrderAt cosFactor s = 1 := by
    refine hcos_analytic.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hcos_zero ?_
    have harg := ((hasDerivAt_id s).const_mul (π : ℂ)).div_const (2 : ℂ)
    have hderiv : deriv cosFactor s = -sin (π * s / 2) * ((π : ℂ) / 2) := by
      simpa only [cosFactor, id_eq, mul_one] using harg.ccos.deriv
    rw [hderiv]
    exact mul_ne_zero (neg_ne_zero.mpr hsin_ne) (div_ne_zero hpi (by norm_num))
  have hreflect_analytic : AnalyticAt ℂ reflect s := by
    unfold reflect
    fun_prop
  have hreflect_deriv : deriv reflect s ≠ 0 := by
    rw [show deriv reflect s = -(1 : ℂ) from ((hasDerivAt_id s).const_sub (1 : ℂ)).deriv]
    exact neg_ne_zero.mpr one_ne_zero
  have horder : analyticOrderAt riemannZeta (reflect s) = 1 := by
    rw [← analyticOrderAt_comp_of_deriv_ne_zero hreflect_analytic hreflect_deriv,
      analyticOrderAt_congr hfunctional, ← Pi.mul_def, analyticOrderAt_mul hregular hcos_analytic,
      hregular.analyticOrderAt_eq_zero.mpr hregular_ne, hcos_order, zero_add]
  rw [← hreflect, analyticOrderNatAt, horder]
  rfl

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.trivial_multiplicity' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.trivial_multiplicity
