module

public import LegendreConjecture.PairEulerFactor

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The first and mixed derivatives of the unswapped arithmetic Euler product. -/

public section

namespace LegendreConjecture.OneSidedZeros

/-- The arithmetic factor in the unswapped ratios main term. -/
@[expose] noncomputable def ratioProduct (z u v : ℂ) : ℂ :=
  ∏' p : Nat.Primes, (1 - ratioFactor z u p * ratioFactor z v p)

theorem ratioProduct_zero (z u : ℂ) : ratioProduct z u 0 = 1 := by
  simp [ratioProduct, ratioFactor_zero]

private theorem summable_prime_rpow (c a : ℝ) (ha : 1 < a) :
    Summable (fun p : Nat.Primes ↦ c / ((p : ℕ) : ℝ) ^ a) := by
  have h := (Real.summable_one_div_nat_rpow.mpr ha).mul_left c
  simp only [div_eq_mul_inv, one_mul] at h ⊢
  exact h.comp_injective Nat.Primes.coe_nat_injective

private theorem norm_ratioFactor_mul_ratioSlope {z u : ℂ} (hz : 0 < z.re) (hu : ‖u‖ < z.re)
    (p : Nat.Primes) :
    ‖ratioFactor z u p * ratioSlope z p‖ ≤ 32 / ((p : ℕ) : ℝ) ^ (7 / 4 : ℝ) := by
  have hp : (0 : ℝ) < (p : ℕ) := by exact_mod_cast p.property.pos
  rw [norm_mul]
  calc
    _ ≤ (4 / (p : ℕ)) * (8 / ((p : ℕ) : ℝ) ^ (3 / 4 : ℝ)) :=
      mul_le_mul (ratioFactor_bounds hz hu p).1 (ratioSlope_bound hz p) (norm_nonneg _)
        (by positivity)
    _ = _ := by
      rw [div_mul_div_comm, show (7 / 4 : ℝ) = 1 + 3 / 4 by norm_num, Real.rpow_add hp,
        Real.rpow_one]
      norm_num

/-- Differentiate the Euler product in its second increment at zero. -/
theorem ratioProduct_hasDerivAt {z u : ℂ} (hz : 0 < z.re) (hu : ‖u‖ < z.re) :
    HasDerivAt (ratioProduct z u) (∑' p : Nat.Primes, ratioFactor z u p * ratioSlope z p) 0 := by
  let K := Metric.ball (0 : ℂ) z.re
  have hK : IsOpen K := Metric.isOpen_ball
  have h0 : 0 ∈ K := Metric.mem_ball_self hz
  let a (p : Nat.Primes) (v : ℂ) := ratioFactor z u p * ratioFactor z v p
  let f (p : Nat.Primes) (v : ℂ) := 1 - a p v
  have ha (p : Nat.Primes) : DifferentiableOn ℂ (a p) K :=
    fun v hv ↦
      ((ratioFactor_bounds hz (mem_ball_zero_iff.mp hv) p).2.const_mul _).differentiableWithinAt
  have hd (p : Nat.Primes) : DifferentiableOn ℂ (f p) K :=
    (ha p).const_sub 1
  have hbound (p : Nat.Primes) (v : ℂ) (hv : v ∈ K) :
      ‖-a p v‖ ≤ 16 / ((p : ℕ) : ℝ) ^ (2 : ℝ) := by
    simp only [a, norm_neg, norm_mul]
    calc
      _ ≤ (4 / (p : ℕ) : ℝ) * (4 / (p : ℕ)) :=
        mul_le_mul (ratioFactor_bounds hz hu p).1
          (ratioFactor_bounds hz (mem_ball_zero_iff.mp hv) p).1 (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [← sq, div_pow, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
        norm_num
  have hm : MultipliableLocallyUniformlyOn f K := by
    simpa only [f, sub_eq_add_neg] using
      Summable.multipliableLocallyUniformlyOn_one_add hK
        (summable_prime_rpow 16 2 (by norm_num)) (.of_forall hbound)
        (fun p ↦ (ha p).neg.continuousOn)
  have hf0 (p : Nat.Primes) : f p 0 = 1 := by
    simp [f, a, ratioFactor_zero]
  have hlog (p : Nat.Primes) : logDeriv (f p) 0 = ratioFactor z u p * ratioSlope z p := by
    have h := ((ratioFactor_slope hz p).const_mul (ratioFactor z u p)).const_sub 1
    rw [logDeriv_apply, hf0 p, div_one]
    simpa only [f, a, mul_neg, neg_neg] using h.deriv
  have hlogs : Summable (fun p ↦ logDeriv (f p) 0) := by
    simp only [hlog]
    exact (summable_prime_rpow 32 (7 / 4) (by norm_num)).of_norm_bounded
      (norm_ratioFactor_mul_ratioSlope hz hu)
  have hne : (∏' p, f p 0) ≠ 0 := by
    change ratioProduct z u 0 ≠ 0
    rw [ratioProduct_zero]
    exact one_ne_zero
  have he := logDeriv_tprod_eq_tsum hK h0 (fun p ↦ hf0 p ▸ one_ne_zero) hd hlogs hm hne
  rw [logDeriv_apply] at he
  change deriv (ratioProduct z u) 0 / ratioProduct z u 0 = _ at he
  simp only [ratioProduct_zero, div_one, hlog] at he
  rw [← he]
  have hdiff := hm.hasProdLocallyUniformlyOn.differentiableOn
    (.of_forall fun s ↦ DifferentiableOn.fun_finsetProd fun p _ ↦ hd p) hK
  exact (hdiff.differentiableAt (hK.mem_nhds h0)).hasDerivAt

/-- Differentiating the first derivative gives the negative prime sum in the main term. -/
theorem ratioProduct_mixed {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (fun u ↦ ∑' p : Nat.Primes, ratioFactor z u p * ratioSlope z p)
      (-(∑' p : Nat.Primes, pairPrimeTerm z p)) 0 := by
  let K := Metric.ball (0 : ℂ) z.re
  have hK : IsOpen K := Metric.isOpen_ball
  have h0 : 0 ∈ K := Metric.mem_ball_self hz
  let f (p : Nat.Primes) (u : ℂ) := ratioFactor z u p * ratioSlope z p
  have hd (p : Nat.Primes) : DifferentiableOn ℂ (f p) K :=
    fun u hu ↦
      ((ratioFactor_bounds hz (mem_ball_zero_iff.mp hu) p).2.mul_const _).differentiableWithinAt
  have hb (p : Nat.Primes) (u : ℂ) (hu : u ∈ K) :
      ‖f p u‖ ≤ 32 / ((p : ℕ) : ℝ) ^ (7 / 4 : ℝ) :=
    norm_ratioFactor_mul_ratioSlope hz (mem_ball_zero_iff.mp hu) p
  have hs := summable_prime_rpow 32 (7 / 4) (by norm_num)
  have hsum := (Complex.hasSum_deriv_of_summable_norm hs hd hK hb h0).tsum_eq
  have hpoint (p : Nat.Primes) : deriv (f p) 0 = -pairPrimeTerm z p := by
    simpa only [f, neg_mul, ← pow_two, ratioSlope, pairPrimeTerm] using
      ((ratioFactor_slope hz p).mul_const (ratioSlope z p)).deriv
  simp only [hpoint, tsum_neg] at hsum
  rw [hsum]
  exact ((Complex.differentiableOn_tsum_of_summable_norm hs hd hK hb).differentiableAt
    (hK.mem_nhds h0)).hasDerivAt

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.ratioProduct_hasDerivAt' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.ratioProduct_hasDerivAt

/-- info: 'LegendreConjecture.OneSidedZeros.ratioProduct_mixed' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.ratioProduct_mixed
