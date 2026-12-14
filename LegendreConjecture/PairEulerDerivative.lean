module

public import LegendreConjecture.PairEulerProduct
public import LegendreConjecture.PairCauchy

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The mixed derivative of the unswapped zeta-ratios main term. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Complex Filter
open scoped Topology

private theorem one_lt_re_shift {z u : ℂ} (hu : ‖u‖ < z.re) :
    1 < (1 + z + u).re := by
  simp only [add_re, one_re]
  linarith [neg_le_abs u.re, abs_re_le_norm u]

private theorem ne_one_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : s ≠ 1 := by
  rintro rfl
  exact (lt_irrefl 1) hs

private theorem one_sub_prime_cpow_ne_zero {w : ℂ} (hw : 0 < w.re) (p : Nat.Primes) :
    1 - ((p : ℕ) : ℂ) ^ (-w) ≠ 0 := by
  have h : ‖((p : ℕ) : ℂ) ^ (-w)‖ < 1 := by
    rw [norm_natCast_cpow_of_pos p.property.pos, neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast p.property.one_lt) (neg_neg_of_pos hw)
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at h
  exact (lt_irrefl 1) h

private theorem pairZetaArithmeticFactor_add {s t z u v : ℂ}
    (hst : s + t = 1 + z) (hu : 1 < (1 + z + u).re) (hv : 1 < (1 + z + v).re)
    (p : Nat.Primes) :
    pairZetaArithmeticFactor (s + u) (t + v) s t p =
      1 - ratioFactor z u p * ratioFactor z v p := by
  have h₁ : s + u + t = 1 + z + u := by rw [add_right_comm, hst]
  have h₂ : t + v + s = 1 + z + v := by rw [add_right_comm, add_comm t s, hst]
  have h₃ := one_sub_prime_cpow_ne_zero (zero_lt_one.trans hu) p
  have h₄ := one_sub_prime_cpow_ne_zero (zero_lt_one.trans hv) p
  simp only [pairZetaArithmeticFactor, ratioFactor, h₁, h₂, hst]
  field_simp
  ring

private theorem pairRatioUnswapped_eq {H r : ℝ} {u v : ℂ}
    (hu : ‖u‖ < (pairRatioShift H r).re) (hv : ‖v‖ < (pairRatioShift H r).re) :
    let z := pairRatioShift H r
    pairRatioUnswapped H r u v = (H : ℂ) *
      ((riemannZeta (1 + z + u + v) / riemannZeta (1 + z + u)) /
        (riemannZeta (1 + z + v) / riemannZeta (1 + z)) * ratioProduct z u v) := by
  let z := pairRatioShift H r
  let s : ℂ := (1 / 2 + pairSigma H : ℝ)
  let t : ℂ := s + r * I
  have hst : s + t = 1 + z := by
    simp only [s, t, z, pairRatioShift, ofReal_add, ofReal_div, ofReal_mul, ofReal_one,
      ofReal_ofNat]
    ring
  have h₁ : s + u + (t + v) = 1 + z + u + v := by rw [← hst]; ring
  have h₂ : s + u + t = 1 + z + u := by rw [add_right_comm, hst]
  have h₃ : t + v + s = 1 + z + v := by rw [add_right_comm, add_comm t s, hst]
  have hU : 1 < (1 + z + u).re := one_lt_re_shift hu
  have hV : 1 < (1 + z + v).re := one_lt_re_shift hv
  have hprod : (∏' p : Nat.Primes, pairZetaArithmeticFactor (s + u) (t + v) s t p) =
      ratioProduct z u v := by
    unfold ratioProduct
    congr 1
    exact funext (pairZetaArithmeticFactor_add hst hU hV)
  change (H : ℂ) * pairZetaEulerModel (s + u) (t + v) s t = _
  rw [pairZetaEulerModel, hprod, h₁, h₂, h₃, hst]
  simp only [pairReciprocalZeta, ite_eq_right (ne_one_of_one_lt_re hU),
    ite_eq_right (ne_one_of_one_lt_re hV),
    div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

private theorem shift_hasDerivAt {f : ℂ → ℂ} {s : ℂ} (hf : DifferentiableAt ℂ f s) :
    HasDerivAt (fun v ↦ f (s + v)) (deriv f s) 0 := by
  simpa only [Function.comp_def, id_eq, mul_one] using
    hf.hasDerivAt.comp_of_eq 0 ((hasDerivAt_id (0 : ℂ)).const_add s) (by simp)

private theorem hasDerivAt_normalizedZeta {s : ℂ} (hs : 1 < s.re) :
    HasDerivAt (fun v ↦ riemannZeta (s + v) / riemannZeta s) (logDeriv riemannZeta s) 0 :=
  (shift_hasDerivAt (differentiableAt_riemannZeta (ne_one_of_one_lt_re hs))).div_const _

private theorem deriv_pairRatioUnswapped {H r : ℝ} {u : ℂ}
    (hu : ‖u‖ < (pairRatioShift H r).re) :
    let z := pairRatioShift H r
    deriv (pairRatioUnswapped H r u) 0 = (H : ℂ) *
      (logDeriv riemannZeta (1 + z + u) - logDeriv riemannZeta (1 + z) +
        ∑' p : Nat.Primes, ratioFactor z u p * ratioSlope z p) := by
  let z := pairRatioShift H r
  have hz : 0 < z.re := (norm_nonneg u).trans_lt hu
  have h₀ : 1 < (1 + z).re := by simp [hz]
  have hU := one_lt_re_shift hu
  have hcenter (s : ℂ) (hs : 1 < s.re) : riemannZeta (s + 0) / riemannZeta s = 1 := by
    simp [riemannZeta_ne_zero_of_one_lt_re hs]
  have hdiv := (hasDerivAt_normalizedZeta hU).div (hasDerivAt_normalizedZeta h₀)
    (by rw [hcenter _ h₀]; exact one_ne_zero)
  have hprod := (hdiv.mul (ratioProduct_hasDerivAt hz hu)).const_mul (H : ℂ)
  have h := hprod.congr_of_eventuallyEq (by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hz] with v hv
    exact pairRatioUnswapped_eq hu (mem_ball_zero_iff.mp hv))
  simpa only [Pi.div_apply, hcenter _ hU, hcenter _ h₀, ratioProduct_zero, mul_one, one_mul,
    one_pow, div_one] using h.deriv

/-- Differentiating the unswapped zeta-ratios term in both numerator shifts yields
the coefficient `H P₁` on the right of the pole. -/
theorem mixedDeriv_pairRatioUnswapped {H r : ℝ} (hσ : 0 < pairSigma H) :
    deriv (fun u ↦ deriv (pairRatioUnswapped H r u) 0) 0 =
      (H : ℂ) * pairP₁ (pairRatioShift H r) := by
  let z := pairRatioShift H r
  have hz : 0 < z.re := by
    simp [z, pairRatioShift]
    linarith
  have hz₁ : 1 < (1 + z).re := by simp [hz]
  have hζ := analyticOn_riemannZeta (1 + z) (by simpa using ne_one_of_one_lt_re hz₁)
  have hlog : AnalyticAt ℂ (logDeriv riemannZeta) (1 + z) :=
    hζ.deriv.div hζ (riemannZeta_ne_zero_of_one_lt_re hz₁)
  have h := (((shift_hasDerivAt hlog.differentiableAt).sub_const
    (logDeriv riemannZeta (1 + z))).add (ratioProduct_mixed hz)).const_mul (H : ℂ)
  have h' := h.congr_of_eventuallyEq (by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hz] with u hu
    exact deriv_pairRatioUnswapped (mem_ball_zero_iff.mp hu))
  simpa only [pairP₁, sub_eq_add_neg] using h'.deriv

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.mixedDeriv_pairRatioUnswapped' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.mixedDeriv_pairRatioUnswapped
