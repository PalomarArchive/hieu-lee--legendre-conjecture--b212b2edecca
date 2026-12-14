module

public import LegendreConjecture.CurvatureKernel

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Positivity of the cardinal kernel and testing its energy against a finite integer grid. -/

public section
noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Finset Real MeasureTheory

/-- The Gram energy of the weighted frequencies for the cardinal kernel. -/
@[expose] def cardinalEnergy {ι : Type*} (S : Finset ι) (c x : ι → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, c i * c j * cardinalKernel (x i - x j)

/-- The cosine Gram form is the sum of the squared cosine and sine moments. -/
theorem cosine_gram_nonneg {ι : Type*} (S : Finset ι) (c x : ι → ℝ) :
    0 ≤ ∑ i ∈ S, ∑ j ∈ S, c i * c j * cos (x i - x j) := by
  calc
    0 ≤ (∑ i ∈ S, c i * cos (x i)) ^ 2 + (∑ i ∈ S, c i * sin (x i)) ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    _ = _ := by
      simp_rw [cos_sub, mul_add, sum_add_distrib, pow_two, sum_mul, mul_sum]
      congr 1 <;> exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- The triangle representation expresses the cardinal Gram form as a nonnegative integral. -/
theorem cardinalEnergy_nonneg {ι : Type*} (S : Finset ι) (c x : ι → ℝ) :
    0 ≤ cardinalEnergy S c x := by
  let f (i j : ι) (t : ℝ) := c i * c j * (2 * (1 - t) * cos (2 * π * (x i - x j) * t))
  have hf (i j : ι) : Continuous (f i j) := by
    dsimp [f]
    fun_prop
  have hIntegral :
      (∫ t in (0 : ℝ)..1, ∑ i ∈ S, ∑ j ∈ S, f i j t) = cardinalEnergy S c x := by
    rw [intervalIntegral.integral_finsetSum
      (fun i _ ↦ (continuous_finsetSum S fun j _ ↦ hf i j).intervalIntegrable _ _)]
    unfold cardinalEnergy
    refine sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hf i j).intervalIntegrable _ _]
    exact sum_congr rfl fun j _ ↦ by
      dsimp only [f]
      rw [intervalIntegral.integral_const_mul, cardinalKernel_triangle]
  rw [← hIntegral]
  refine intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ ?_
  have hphase (i j : ι) :
      2 * π * (x i - x j) * t = 2 * π * x i * t - 2 * π * x j * t := by ring
  change 0 ≤ ∑ i ∈ S, ∑ j ∈ S, c i * c j * (2 * (1 - t) * cos (2 * π * (x i - x j) * t))
  simp_rw [hphase, ← mul_left_comm (2 * (1 - t)), ← mul_sum]
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ht.2))
    (cosine_gram_nonneg S c fun i ↦ 2 * π * x i * t)

private theorem cardinalKernel_sub_swap (x y : ℝ) :
    cardinalKernel (x - y) = cardinalKernel (y - x) := by
  rw [cardinalKernel, cardinalKernel, show π * (y - x) = -(π * (x - y)) by ring, sinc_neg]

private theorem cardinalEnergy_disjSum_grid {ι : Type*} (S : Finset ι) (c x : ι → ℝ)
    (J : Finset ℤ) (d : ℤ → ℝ) :
    cardinalEnergy (S.disjSum J) (Sum.elim c d) (Sum.elim x fun k ↦ (k : ℝ)) =
      cardinalEnergy S c x + 2 * (∑ k ∈ J, d k * ∑ i ∈ S, c i * cardinalKernel (x i - k)) +
        ∑ k ∈ J, d k ^ 2 := by
  have hleft :
      (∑ i ∈ S, ∑ k ∈ J, c i * d k * cardinalKernel (x i - k)) =
        ∑ k ∈ J, d k * ∑ i ∈ S, c i * cardinalKernel (x i - k) := by
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  have hright :
      (∑ k ∈ J, ∑ i ∈ S, d k * c i * cardinalKernel ((k : ℝ) - x i)) =
        ∑ k ∈ J, d k * ∑ i ∈ S, c i * cardinalKernel (x i - k) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [cardinalKernel_sub_swap (k : ℝ), mul_assoc]
  have hgrid :
      (∑ k ∈ J, ∑ l ∈ J, d k * d l * cardinalKernel ((k : ℝ) - l)) =
        ∑ k ∈ J, d k ^ 2 := by
    refine sum_congr rfl fun k hk ↦ ?_
    simp_rw [cardinalKernel_int, mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq, ite_eq_left hk, pow_two]
  simp only [cardinalEnergy, sum_disjSum, Sum.elim_inl, Sum.elim_inr, sum_add_distrib,
    hleft, hright, hgrid]
  ring

/-- The integer-grid correlations satisfy the finite Bessel inequality for the cardinal kernel. -/
private theorem cardinalEnergy_grid_sq_le {ι : Type*} (S : Finset ι) (c x : ι → ℝ)
    (J : Finset ℤ) :
    (∑ k ∈ J, (∑ i ∈ S, c i * cardinalKernel (x i - k)) ^ 2) ≤ cardinalEnergy S c x := by
  let b (k : ℤ) := ∑ i ∈ S, c i * cardinalKernel (x i - k)
  have h := cardinalEnergy_nonneg (S.disjSum J) (Sum.elim c fun k ↦ -b k)
    (Sum.elim x fun k ↦ (k : ℝ))
  rw [cardinalEnergy_disjSum_grid] at h
  change 0 ≤ cardinalEnergy S c x + 2 * (∑ k ∈ J, -b k * b k) + ∑ k ∈ J, (-b k) ^ 2 at h
  simp only [neg_mul, ← pow_two, sum_neg_distrib, neg_sq] at h
  linarith only [h]

/-- Testing the cardinal correlations against arbitrary integer-grid weights costs at most
the cardinal energy times the squared mass of the weights. -/
theorem cardinalEnergy_test {ι : Type*} (S : Finset ι) (c x : ι → ℝ) (J : Finset ℤ) (g : ℤ → ℝ) :
    (∑ i ∈ S, c i * ∑ k ∈ J, g k * cardinalKernel (x i - k)) ^ 2 ≤
      cardinalEnergy S c x * ∑ k ∈ J, g k ^ 2 := by
  let b (k : ℤ) := ∑ i ∈ S, c i * cardinalKernel (x i - k)
  have htest :
      (∑ i ∈ S, c i * ∑ k ∈ J, g k * cardinalKernel (x i - k)) =
        ∑ k ∈ J, b k * g k := by
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    dsimp only [b]
    rw [sum_mul]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [htest]
  exact (sum_mul_sq_le_sq_mul_sq J b g).trans
    (mul_le_mul_of_nonneg_right (cardinalEnergy_grid_sq_le S c x J)
      (sum_nonneg fun k _ ↦ sq_nonneg (g k)))

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.cardinalEnergy_test' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.cardinalEnergy_test
