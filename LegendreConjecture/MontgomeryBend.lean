module

public import LegendreConjecture.CurvatureGram

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A three-sample bound on the cardinal energy of the cosine coefficients. -/

public section
noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Finset Real intervalIntegral

/-- The ordinary unnormalized Montgomery pair sum at phase `y`. -/
@[expose] def montgomeryF {ι : Type*} (S : Finset ι) (m u : ι → ℝ) (y : ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, m i * m j * (4 * cos ((u i - u j) * y) / (4 + (u i - u j) ^ 2))

/-- The hyperbolically weighted second difference of the Montgomery pair sum. -/
@[expose] def montgomeryBend {ι : Type*} (S : Finset ι) (m u : ι → ℝ) (y a : ℝ) : ℝ :=
  2 * cosh (2 * a) * montgomeryF S m u y - montgomeryF S m u (y + a) -
    montgomeryF S m u (y - a)

private theorem integral_bendKernel (a d : ℝ) :
    (∫ t in (0 : ℝ)..1, 4 * a * sinh (2 * a * (1 - t)) * cos (a * d * t)) =
      8 * (cosh (2 * a) - cos (a * d)) / (4 + d ^ 2) := by
  let q (t : ℝ) := 2 * a * (1 - t)
  let r (t : ℝ) := a * d * t
  let F (t : ℝ) := 4 * (-2 * cosh (q t) * cos (r t) + d * sinh (q t) * sin (r t)) /
    (4 + d ^ 2)
  have hd : 4 + d ^ 2 ≠ 0 := by positivity
  have hq (t : ℝ) : HasDerivAt q (2 * a * -1) t :=
    ((hasDerivAt_id t).const_sub 1).const_mul (2 * a)
  have hr (t : ℝ) : HasDerivAt r (a * d) t := by
    simpa only [r, id_eq, mul_one] using (hasDerivAt_id t).const_mul (a * d)
  have hF (t : ℝ) :
      HasDerivAt F (4 * a * sinh (q t) * cos (r t)) t := by
    have h := ((((hq t).cosh.const_mul (-2)).mul (hr t).cos).add
      (((hq t).sinh.const_mul d).mul (hr t).sin)).const_mul 4
    convert h.div_const (4 + d ^ 2) using 1
    field_simp [hd]
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF t)
    ((by fun_prop : Continuous (fun t : ℝ ↦
      4 * a * sinh (2 * a * (1 - t)) * cos (a * d * t))).intervalIntegrable _ _)]
  simp only [F, q, r, sub_self, mul_zero, cosh_zero, sinh_zero, zero_mul, add_zero,
    mul_one, sub_zero, cos_zero, sin_zero]
  ring

private def cosineGram {ι : Type*} (S : Finset ι) (c u : ι → ℝ) (a t : ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, c i * c j * cos (a * (u i - u j) * t)

private theorem continuous_cosineGram {ι : Type*} (S : Finset ι) (c u : ι → ℝ) (a : ℝ) :
    Continuous (cosineGram S c u a) := by
  unfold cosineGram
  exact continuous_finsetSum S fun i _ ↦ continuous_finsetSum S fun j _ ↦ by fun_prop

private theorem cosineGram_nonneg {ι : Type*} (S : Finset ι) (c u : ι → ℝ) (a t : ℝ) :
    0 ≤ cosineGram S c u a t := by
  simpa only [cosineGram, ← sub_mul, ← mul_sub] using
    cosine_gram_nonneg S c (fun i ↦ a * u i * t)

private theorem integral_cosineGram {ι : Type*} (S : Finset ι) (c u : ι → ℝ) (a : ℝ)
    (w : ℝ → ℝ) (hw : Continuous w) :
    (∫ t in (0 : ℝ)..1, w t * cosineGram S c u a t) =
      ∑ i ∈ S, ∑ j ∈ S, c i * c j * ∫ t in (0 : ℝ)..1, w t * cos (a * (u i - u j) * t) := by
  let f i j (t : ℝ) := c i * c j * (w t * cos (a * (u i - u j) * t))
  have hf (i j : ι) : Continuous (f i j) := by dsimp [f]; fun_prop
  calc
    _ = ∫ t in (0 : ℝ)..1, ∑ i ∈ S, ∑ j ∈ S, f i j t := by
      apply integral_congr
      intro t _
      simp only [cosineGram, mul_sum]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by dsimp [f]; ring
    _ = _ := by
      rw [integral_finsetSum (fun i _ ↦
        (continuous_finsetSum S (fun j _ ↦ hf i j)).intervalIntegrable _ _)]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum (fun j _ ↦ (hf i j).intervalIntegrable _ _)]
      exact sum_congr rfl fun j _ ↦ integral_const_mul _ _

private theorem montgomeryBend_eq_integral {ι : Type*} (S : Finset ι) (m u : ι → ℝ)
    (y a : ℝ) :
    montgomeryBend S m u y a = ∫ t in (0 : ℝ)..1,
      4 * a * sinh (2 * a * (1 - t)) *
        (cosineGram S (fun i ↦ m i * cos (u i * y)) u a t +
          cosineGram S (fun i ↦ m i * sin (u i * y)) u a t) := by
  let w (t : ℝ) := 4 * a * sinh (2 * a * (1 - t))
  let c i := m i * cos (u i * y)
  let s i := m i * sin (u i * y)
  have hw : Continuous w := by dsimp [w]; fun_prop
  have hc : Continuous (fun t ↦ w t * cosineGram S c u a t) :=
    hw.mul (continuous_cosineGram S c u a)
  have hs : Continuous (fun t ↦ w t * cosineGram S s u a t) :=
    hw.mul (continuous_cosineGram S s u a)
  change _ = ∫ t in (0 : ℝ)..1, w t * (cosineGram S c u a t + cosineGram S s u a t)
  simp only [mul_add]
  rw [integral_add (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _),
    integral_cosineGram S c u a w hw, integral_cosineGram S s u a w hw]
  simp only [montgomeryBend, montgomeryF, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, c, s]
  refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
  rw [show (∫ t in (0 : ℝ)..1, w t * cos (a * (u i - u j) * t)) = _ from
    integral_bendKernel a (u i - u j)]
  rw [mul_add, mul_sub, cos_add, cos_sub, sub_mul (u i) (u j) y,
    cos_sub (u i * y) (u j * y), mul_comm (u i - u j) a]
  ring

/-- Three neighboring Montgomery samples bound the sinc-squared energy of the real phase. -/
theorem cardinalEnergy_le_bend {ι : Type*} (S : Finset ι) (m u : ι → ℝ)
    (y : ℝ) {a : ℝ} (ha : 0 < a) :
    4 * a ^ 2 * cardinalEnergy S (fun i ↦ m i * cos (u i * y))
      (fun i ↦ a * u i / (2 * π)) ≤ montgomeryBend S m u y a := by
  let c i := m i * cos (u i * y)
  let s i := m i * sin (u i * y)
  have htriangle : (∫ t in (0 : ℝ)..1, 2 * (1 - t) * cosineGram S c u a t) =
      cardinalEnergy S c (fun i ↦ a * u i / (2 * π)) := by
    rw [integral_cosineGram S c u a _ (by fun_prop), cardinalEnergy]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    have hphase : 2 * π * (a * u i / (2 * π) - a * u j / (2 * π)) = a * (u i - u j) := by
      field_simp [pi_ne_zero]
    rw [← cardinalKernel_triangle, hphase]
  change 4 * a ^ 2 * cardinalEnergy S c _ ≤ _
  rw [← htriangle, ← integral_const_mul, montgomeryBend_eq_integral]
  change (∫ t in (0 : ℝ)..1, 4 * a ^ 2 * (2 * (1 - t) * cosineGram S c u a t)) ≤
    ∫ t in (0 : ℝ)..1, 4 * a * sinh (2 * a * (1 - t)) *
      (cosineGram S c u a t + cosineGram S s u a t)
  have hc := continuous_cosineGram S c u a
  have hs := continuous_cosineGram S s u a
  have htent : Continuous (fun t : ℝ ↦ 2 * (1 - t)) := by fun_prop
  have hw : Continuous (fun t : ℝ ↦ 4 * a * sinh (2 * a * (1 - t))) := by fun_prop
  apply integral_mono_on (by norm_num)
    ((continuous_const.mul (htent.mul hc)).intervalIntegrable _ _)
    ((hw.mul (hc.add hs)).intervalIntegrable _ _)
  intro t ht
  have hx : 0 ≤ 2 * a * (1 - t) := by
    exact mul_nonneg (by positivity) (sub_nonneg.mpr ht.2)
  have hx' := self_le_sinh_iff.mpr hx
  calc
    _ = (4 * a * (2 * a * (1 - t))) * cosineGram S c u a t := by
      change 4 * a ^ 2 * (2 * (1 - t) * cosineGram S c u a t) = _
      ring
    _ ≤ (4 * a * sinh (2 * a * (1 - t))) * cosineGram S c u a t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx' (by positivity))
        (cosineGram_nonneg S c u a t)
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (cosineGram_nonneg S s u a t))
      (mul_nonneg (by positivity) (hx.trans hx'))

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.cardinalEnergy_le_bend' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.cardinalEnergy_le_bend
