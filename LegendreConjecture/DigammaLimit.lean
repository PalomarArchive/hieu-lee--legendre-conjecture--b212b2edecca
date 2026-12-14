module

public import LegendreConjecture.DigammaQuadrature
public import LegendreConjecture.DigammaSlope
public import LegendreConjecture.ZetaTrapAnalytic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The vertical digamma estimate from the real slopes of the Euler approximants. -/

@[expose] public section

namespace ZetaPrimeTrap

open Complex Filter Set
open scoped Topology

private theorem digamma_re_sub_log_bound {x y : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1)
    (hy : 1 ≤ y) : |(digamma ((x : ℂ) + (y : ℂ) * I)).re - Real.log y| ≤ 10 / y := by
  have hy₀ := zero_lt_one.trans_le hy
  let Fₙ (n : ℕ) (u : ℝ) := Real.log ‖GammaSeq ((u : ℂ) + (y : ℂ) * I) n‖ - u * Real.log y
  let F (u : ℝ) := Real.log ‖Gamma ((u : ℂ) + (y : ℂ) * I)‖ - u * Real.log y
  have hlim (u : ℝ) (hu : 0 < u) : Tendsto (fun n ↦ Fₙ n u) atTop (𝓝 (F u)) := by
    have hz : Gamma ((u : ℂ) + (y : ℂ) * I) ≠ 0 :=
      Gamma_ne_zero_of_re_pos (by simpa using hu)
    exact ((GammaSeq_tendsto_Gamma _).norm.log (norm_ne_zero_iff.mpr hz)).sub_const _
  have hbound (v : ℝ) (hv : v ∈ Ioo (0 : ℝ) 1) : ‖F v - F x‖ ≤ 10 / y * ‖v - x‖ := by
    apply le_of_tendsto (((hlim v hv.1).sub (hlim x hx.1)).norm)
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (y ^ 2)] with n hn
    have hnpos : 0 < n := by
      exact_mod_cast (pow_pos hy₀ 2).trans_le hn
    refine (convex_Ioo (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (s := Ioo (0 : ℝ) 1) (f := Fₙ n)
      (fun u hu ↦ ((gammaSeq_log_slope (y := y) hu.1 hnpos).fun_sub
        (hasDerivAt_mul_const (Real.log y))).hasDerivWithinAt) ?_ hx hv
    intro u hu
    simpa only [Real.norm_eq_abs] using reciprocal_quadrature hu.1 hu.2.le hy n hn
  have hderiv : HasDerivAt F ((digamma ((x : ℂ) + (y : ℂ) * I)).re - Real.log y) x :=
    (gamma_log_slope (y := y) hx.1).fun_sub (hasDerivAt_mul_const (Real.log y))
  have hnhds : ∀ᶠ v in 𝓝 x, v ∈ Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds hx
  rw [← Real.norm_eq_abs]
  exact hderiv.le_of_lip' (div_nonneg (by norm_num) hy₀.le)
    (hnhds.mono hbound)

/-- For `1 / 2 ≤ σ ≤ 1` and `2 ≤ t`, the real part of digamma at `(σ + it) / 2`
differs from `log (t / 2)` by at most `20 / t`. -/
theorem digamma_vertical_estimate : DigammaVerticalEstimate := by
  refine ⟨20, by norm_num, 2, ?_⟩
  intro σ hσ t ht
  have hz : ((σ : ℂ) + (t : ℂ) * I) / 2 =
      ((σ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [hz, show (20 : ℝ) / t = 10 / (t / 2) by ring]
  exact digamma_re_sub_log_bound ⟨by linarith [hσ.1], by linarith [hσ.2]⟩ (by linarith)

end ZetaPrimeTrap

/-- info: 'ZetaPrimeTrap.digamma_vertical_estimate' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZetaPrimeTrap.digamma_vertical_estimate
