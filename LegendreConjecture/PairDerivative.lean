module

public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import LegendreConjecture.ZetaHalfPlane
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The differentiated zeta-ratios main terms and their dyadic error. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Complex MeasureTheory

/-- The displacement of the two denominator arguments from the critical line. -/
@[expose] noncomputable def pairSigma (H : ℝ) : ℝ := 1 / Real.log H

/-- The argument of the differentiated main terms. -/
@[expose] noncomputable def pairRatioShift (H r : ℝ) : ℂ := (2 * pairSigma H : ℝ) + r * I

/-- The prime summand in Gou–Wang–Xu (2.9). -/
@[expose] noncomputable def pairPrimeTerm (z : ℂ) (p : Nat.Primes) : ℂ :=
  ((Real.log (p : ℕ) : ℂ) / ((p : ℕ) ^ (1 + z) - 1)) ^ 2

/-- The part subtracted from one in each Euler factor of (2.10). -/
@[expose] noncomputable def pairEulerTerm (z : ℂ) (p : Nat.Primes) : ℂ :=
  (((p : ℕ) ^ (-z) - 1) / ((p : ℕ) - 1 : ℂ)) ^ 2

/-- The unswapped differentiated main term (P_1). -/
@[expose] noncomputable def pairP₁ (z : ℂ) : ℂ :=
  deriv (logDeriv riemannZeta) (1 + z) - ∑' p : Nat.Primes, pairPrimeTerm z p

/-- The swapped differentiated main term (C_1). -/
@[expose] noncomputable def pairC₁ (z : ℂ) : ℂ :=
  riemannZeta (1 + z) * riemannZeta (1 - z) * ∏' p : Nat.Primes, (1 - pairEulerTerm z p)

/-- The weight of the swapped main term in (5.5). -/
@[expose] noncomputable def pairW (H : ℝ) (z : ℂ) : ℂ :=
  ∫ t in H..2 * H, ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (-z)

/-- The logarithmic-derivative integrand in Lemma 5.2. -/
@[expose] noncomputable def pairZetaIntegrand (H r t : ℝ) : ℂ :=
  let d : ℂ := (1 / 2 + pairSigma H : ℝ)
  logDeriv riemannZeta (d + t * I) * logDeriv riemannZeta (d - t * I + r * I)

/-- The differentiated correlation error (E_H(r)), with both main terms removed. -/
@[expose] noncomputable def pairRatioError (H r : ℝ) : ℂ :=
  let z := pairRatioShift H r
  (∫ t in H..2 * H, pairZetaIntegrand H r t) - (H : ℂ) * pairP₁ z - pairW H z * pairC₁ z

private theorem pairPrime_two_le (p : Nat.Primes) : (2 : ℝ) ≤ (p : ℕ) := by
  exact_mod_cast p.property.two_le

private theorem pairPrimeTerm_norm_le {z : ℂ} (hz : 0 ≤ z.re) (p : Nat.Primes) :
    ‖pairPrimeTerm z p‖ ≤ 64 * (1 / ((p : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
  let x : ℝ := (p : ℕ)
  have h₂ : 2 ≤ x := pairPrime_two_le p
  have hx : 0 < x := by linarith
  have hpow : x ≤ ‖(x : ℂ) ^ (1 + z)‖ := by
    rw [norm_cpow_eq_rpow_re_of_pos hx, add_re, one_re]
    calc
      x = x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hden : x / 2 ≤ ‖(x : ℂ) ^ (1 + z) - 1‖ := by
    have hh := norm_sub_norm_le ((x : ℂ) ^ (1 + z)) 1
    rw [norm_one] at hh
    linarith
  have hreal : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
    convert Real.log_le_rpow_div hx.le (by norm_num : (0 : ℝ) < 1 / 4) using 1
    ring
  have hs : (x ^ (1 / 4 : ℝ) : ℝ) ^ 2 = x ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  have ht : x ^ (3 / 2 : ℝ) * x ^ (1 / 2 : ℝ) = x ^ 2 := by
    rw [← Real.rpow_add hx]
    norm_num
  change ‖(((Real.log x : ℂ) / ((x : ℂ) ^ (1 + z) - 1)) ^ 2)‖ ≤ _
  rw [norm_pow, norm_div, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg (by linarith))]
  calc
    _ ≤ (4 * x ^ (1 / 4 : ℝ) / (x / 2)) ^ 2 := by
      gcongr
    _ = 64 * (1 / x ^ (3 / 2 : ℝ)) := by
      have hpos : 0 < x ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hx _
      rw [div_pow, mul_pow, hs]
      field_simp
      nlinarith only [ht]

private theorem pairEulerTerm_norm_le {z : ℂ} (hz : 0 ≤ z.re) (p : Nat.Primes) :
    ‖pairEulerTerm z p‖ ≤ 16 * (1 / ((p : ℕ) : ℝ) ^ (2 : ℝ)) := by
  let x : ℝ := (p : ℕ)
  have h₂ : 2 ≤ x := pairPrime_two_le p
  have hx : 0 < x := by linarith
  have hpow : ‖(x : ℂ) ^ (-z)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos hx, neg_re, ← Real.rpow_zero x]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hnum : ‖(x : ℂ) ^ (-z) - 1‖ ≤ 2 := by
    have hh := norm_sub_le ((x : ℂ) ^ (-z)) 1
    rw [norm_one] at hh
    linarith
  change ‖((((x : ℂ) ^ (-z) - 1) / ((x : ℂ) - 1)) ^ 2)‖ ≤ _
  rw [norm_pow, norm_div, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ x - 1 by linarith)]
  rw [ofReal_one]
  calc
    _ ≤ (2 / (x / 2)) ^ 2 := by
      exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (by linarith))
        (div_le_div₀ (by norm_num) hnum (by linarith) (by linarith)) 2
    _ = 16 * (1 / x ^ (2 : ℝ)) := by
      norm_num [Real.rpow_natCast]
      ring

theorem summable_norm_pairPrimeTerm {z : ℂ} (hz : 0 ≤ z.re) :
    Summable (fun p : Nat.Primes ↦ ‖pairPrimeTerm z p‖) := by
  have h := (Real.summable_one_div_nat_rpow.mpr
    (by norm_num : 1 < (3 / 2 : ℝ))).mul_left 64
  exact (h.subtype Nat.Prime).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (pairPrimeTerm_norm_le hz)

theorem summable_norm_pairEulerTerm {z : ℂ} (hz : 0 ≤ z.re) :
    Summable (fun p : Nat.Primes ↦ ‖pairEulerTerm z p‖) := by
  have h := (Real.summable_one_div_nat_rpow.mpr
    (by norm_num : 1 < (2 : ℝ))).mul_left 16
  exact (h.subtype Nat.Prime).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (pairEulerTerm_norm_le hz)

theorem multipliable_pairEulerFactors {z : ℂ} (hz : 0 ≤ z.re) :
    Multipliable (fun p : Nat.Primes ↦ 1 - pairEulerTerm z p) :=
  multipliable_one_sub_of_summable (summable_norm_pairEulerTerm hz)

private theorem analyticAt_logDeriv_zeta {s : ℂ} (hs : s ≠ 1)
    (hz : riemannZeta s ≠ 0) : AnalyticAt ℂ (logDeriv riemannZeta) s := by
  have ha := analyticOn_riemannZeta s (by simpa using hs)
  exact ha.deriv.div ha hz

private theorem continuous_pairZetaIntegrand (rh : RiemannHypothesis) {H : ℝ}
    (hlog : 0 < Real.log H) (hσ : pairSigma H < 1 / 2) :
    Continuous (Function.uncurry (pairZetaIntegrand H)) := by
  let d : ℝ := 1 / 2 + pairSigma H
  have hσpos : 0 < pairSigma H := one_div_pos.mpr hlog
  have hline (t : ℝ) : AnalyticAt ℂ (logDeriv riemannZeta) ((d : ℂ) + t * I) := by
    have hs : (d : ℂ) + t * I ≠ 1 := by
      intro he
      have hr := congrArg Complex.re he
      simp [d] at hr
      linarith
    refine analyticAt_logDeriv_zeta hs (zetaZeroFree_of_riemannHypothesis rh _ ?_)
    simp [d, hσpos]
  have hc : Continuous (fun t : ℝ ↦ logDeriv riemannZeta ((d : ℂ) + t * I)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      ContinuousAt.comp' (f := fun t : ℝ ↦ (d : ℂ) + t * I)
        (hline t).continuousAt (by fun_prop)
  have hc₁ := hc.comp' (f := Prod.snd (α := ℝ) (β := ℝ)) continuous_snd
  have hc₂ := hc.comp' (continuous_fst.sub continuous_snd)
  convert hc₁.mul hc₂ using 1
  funext ⟨r, t⟩
  simp only [Function.uncurry, pairZetaIntegrand, d, Pi.mul_apply, Pi.sub_apply,
    Complex.ofReal_sub]
  congr 2; ring

theorem intervalIntegrable_pairZetaIntegrand (rh : RiemannHypothesis) {H : ℝ}
    (hlog : 0 < Real.log H) (hσ : pairSigma H < 1 / 2) (r : ℝ) :
    IntervalIntegrable (pairZetaIntegrand H r) volume H (2 * H) :=
  ((continuous_pairZetaIntegrand rh hlog hσ).comp'
    (f := fun t : ℝ ↦ (r, t)) (by fun_prop)).intervalIntegrable _ _

theorem intervalIntegrable_pairW_integrand {H : ℝ} (hH : 0 < H) (z : ℂ) :
    IntervalIntegrable (fun t : ℝ ↦ ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (-z))
      volume H (2 * H) := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.cpow_const (by fun_prop)
  intro t ht
  have h't : 0 < t := by
    rw [Set.uIcc_of_le (by linarith)] at ht
    exact hH.trans_le ht.1
  exact Or.inl (by simpa only [ofReal_re] using div_pos h't (by positivity : 0 < 2 * Real.pi))

private theorem continuous_on_pairPrimeTerm (p : Nat.Primes) :
    ContinuousOn (fun z ↦ pairPrimeTerm z p) {z | 0 ≤ Complex.re z} := by
  let x : ℝ := (p : ℕ)
  have hx : 0 < x := lt_of_lt_of_le (by norm_num) (pairPrime_two_le p)
  have hc : Continuous (fun z : ℂ ↦ (x : ℂ) ^ (1 + z)) :=
    Continuous.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.mpr hx.ne'))
  apply ContinuousOn.pow
  refine continuousOn_const.div (hc.sub continuous_const).continuousOn fun z hz ↦ ?_
  have hnorm : x ≤ ‖(x : ℂ) ^ (1 + z)‖ := by
    rw [norm_cpow_eq_rpow_re_of_pos hx, add_re, one_re]
    calc
      _ = x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le
        ((by norm_num : (1 : ℝ) ≤ 2).trans (pairPrime_two_le p)) (le_add_of_nonneg_right hz)
  intro hzero
  change (x : ℂ) ^ (1 + z) - 1 = 0 at hzero
  rw [sub_eq_zero.mp hzero, norm_one] at hnorm
  exact (by norm_num : ¬ (2 : ℝ) ≤ 1) ((pairPrime_two_le p).trans hnorm)

private theorem continuous_pairEulerTerm (p : Nat.Primes) :
    Continuous (fun z ↦ pairEulerTerm z p) := by
  let x : ℝ := (p : ℕ)
  have hx : 0 < x := lt_of_lt_of_le (by norm_num) (pairPrime_two_le p)
  have hc : Continuous (fun z : ℂ ↦ (x : ℂ) ^ (-z)) :=
    Continuous.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.mpr hx.ne'))
  exact ((hc.sub continuous_const).div_const _).pow 2

private theorem continuousOn_pairEulerProduct {K : Set ℂ} (hK : IsCompact K)
    (hKre : ∀ z ∈ K, 0 ≤ Complex.re z) :
    ContinuousOn (fun z ↦ ∏' p : Nat.Primes, (1 - pairEulerTerm z p)) K := by
  have hu := ((Real.summable_one_div_nat_rpow.mpr (by norm_num : 1 < (2 : ℝ))).mul_left
    16).subtype Nat.Prime
  have h := hu.hasProdUniformlyOn_one_add (K := K) (f := fun p z ↦ -pairEulerTerm z p)
    hK (Filter.Eventually.of_forall fun p z hz ↦ by
      rw [norm_neg]
      exact pairEulerTerm_norm_le (hKre z hz) p)
    (fun p ↦ (continuous_pairEulerTerm p).neg.continuousOn)
  simp only [← sub_eq_add_neg] at h
  exact h.tendstoUniformlyOn.continuousOn (Filter.Frequently.of_forall fun _ ↦
    continuousOn_finsetProd _ (fun p _ ↦
      continuousOn_const.sub (continuous_pairEulerTerm p).continuousOn))

private theorem continuous_pairRatioShift (H : ℝ) : Continuous (pairRatioShift H) := by
  unfold pairRatioShift
  fun_prop

private theorem pairRatioShift_re (H r : ℝ) : (pairRatioShift H r).re = 2 * pairSigma H := by
  simp [pairRatioShift]

private theorem continuous_pairW_shift {H : ℝ} (hH : 0 < H) :
    Continuous (fun r ↦ pairW H (pairRatioShift H r)) := by
  let f (r t : ℝ) :=
    Complex.exp ((Real.log (max H t / (2 * Real.pi)) : ℂ) * (-pairRatioShift H r))
  have hc : Continuous (Function.uncurry f) := by
    have hlog : Continuous (fun p : ℝ × ℝ ↦ Real.log (max H p.2 / (2 * Real.pi))) :=
      (continuous_const.max continuous_snd |>.div_const _).log fun _ ↦
        (div_pos (hH.trans_le (le_max_left _ _)) (by positivity)).ne'
    exact (Complex.continuous_exp.comp' ((Complex.continuous_ofReal.comp' hlog).mul
      ((continuous_pairRatioShift H).comp continuous_fst).neg))
  have hi := continuous_parametric_integral_of_continuous (μ := volume) hc
    (s := Set.Icc H (2 * H)) isCompact_Icc
  convert hi using 1
  funext r
  rw [pairW, intervalIntegral.integral_of_le (show H ≤ 2 * H by linarith),
    ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  have hpos : 0 < t / (2 * Real.pi) := div_pos (hH.trans_le ht.1) (by positivity)
  change ((t / (2 * Real.pi) : ℝ) : ℂ) ^ (-pairRatioShift H r) = f r t
  dsimp only [f]
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hpos.ne'), max_eq_right ht.1,
    ← ofReal_log hpos.le]

theorem intervalIntegrable_pairRatioError (rh : RiemannHypothesis) {H : ℝ}
    (hH : 0 < H) (hlog : 0 < Real.log H) (hσ : pairSigma H < 1 / 2) (a b : ℝ) :
    IntervalIntegrable (pairRatioError H) volume a b := by
  have hσpos : 0 < pairSigma H := one_div_pos.mpr hlog
  have ha (s : ℂ) (hs : 1 / 2 < s.re) (hs₁ : s ≠ 1) :
      AnalyticAt ℂ (logDeriv riemannZeta) s :=
    analyticAt_logDeriv_zeta hs₁ (zetaZeroFree_of_riemannHypothesis rh s hs)
  let K := Set.uIcc a b
  have hK : IsCompact K := isCompact_uIcc
  let z := pairRatioShift H
  have hz (r : ℝ) : 0 < (z r).re := by rw [pairRatioShift_re]; positivity
  have hzne (r : ℝ) : z r ≠ 0 := by
    intro he
    simpa [he] using hz r
  have hz₁ (r : ℝ) : 1 + z r ≠ 1 := by simpa using hzne r
  have hz₂ (r : ℝ) : 1 - z r ≠ 1 := by simpa using hzne r
  have hzc := continuous_pairRatioShift H
  have hP₁ : ContinuousOn (fun r ↦ pairP₁ (z r)) K := by
    apply ContinuousOn.sub
    · apply continuousOn_of_forall_continuousAt
      intro r _
      have hd : ContinuousAt (fun r ↦ 1 + z r) r :=
        (continuous_const.add hzc).continuousAt
      apply ContinuousAt.comp' _ hd
      exact (ha _ (by simp; linarith [hz r]) (hz₁ r)).deriv.continuousAt
    · have hu := ((Real.summable_one_div_nat_rpow.mpr
        (by norm_num : 1 < (3 / 2 : ℝ))).mul_left 64).subtype Nat.Prime
      exact continuousOn_tsum (fun p ↦ (continuous_on_pairPrimeTerm p).comp hzc.continuousOn
        (fun r _ ↦ (hz r).le)) hu (fun p r _ ↦ pairPrimeTerm_norm_le (hz r).le p)
  have hC₁ : ContinuousOn (fun r ↦ pairC₁ (z r)) K := by
    have hA := continuousOn_pairEulerProduct (hK.image hzc)
      (fun _ ⟨r, _, he⟩ ↦ he ▸ (hz r).le)
    have hζ₁ : Continuous (fun r ↦ riemannZeta (1 + z r)) :=
      continuous_iff_continuousAt.mpr fun r ↦
        ContinuousAt.comp' (f := fun r ↦ 1 + z r)
          (differentiableAt_riemannZeta (hz₁ r)).continuousAt
          (continuous_const.add hzc).continuousAt
    have hζ₂ : Continuous (fun r ↦ riemannZeta (1 - z r)) :=
      continuous_iff_continuousAt.mpr fun r ↦
        ContinuousAt.comp' (f := fun r ↦ 1 - z r)
          (differentiableAt_riemannZeta (hz₂ r)).continuousAt
          (continuous_const.sub hzc).continuousAt
    exact (hζ₁.mul hζ₂).continuousOn.mul (hA.comp hzc.continuousOn (Set.mapsTo_image _ _))
  have hZ : Continuous (fun r ↦ ∫ t in H..2 * H, pairZetaIntegrand H r t) := by
    simp only [intervalIntegral.integral_of_le (show H ≤ 2 * H by linarith),
      ← integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous
      (continuous_pairZetaIntegrand rh hlog hσ) isCompact_Icc
  apply ContinuousOn.intervalIntegrable
  exact (hZ.continuousOn.sub (continuousOn_const.mul hP₁)).sub
    ((continuous_pairW_shift hH).continuousOn.mul hC₁)

end LegendreConjecture.OneSidedZeros
