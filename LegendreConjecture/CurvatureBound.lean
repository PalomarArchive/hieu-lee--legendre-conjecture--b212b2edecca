module

public import LegendreConjecture.CurvatureApprox
public import LegendreConjecture.MontgomeryBend
public import LegendreConjecture.FullCutoff
public import LegendreConjecture.ZeroBands

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The full cutoff average is controlled by the Montgomery bend at the square center. -/

public section
noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Finset Real

/-- The three-sample Montgomery bend at the logarithm of the square center. -/
@[expose] def squareBend (n : ℕ) (a : ℝ) : ℝ :=
  montgomeryBend (positiveZeros (2 * π * height n)) zeroMass Complex.im
    (log (squareCenter n)) a

theorem squareBend_nonneg (n : ℕ) {a : ℝ} (ha : 0 < a) : 0 ≤ squareBend n a :=
  (mul_nonneg (show 0 ≤ 4 * a ^ 2 by positivity) (cardinalEnergy_nonneg _ _ _)).trans
    (cardinalEnergy_le_bend (positiveZeros (2 * π * height n)) zeroMass Complex.im
      (log (squareCenter n)) ha)

/-- A finite bound with the squared grid weight cost and the pointwise interpolation error. -/
theorem cutoffAverage_le_bend (n : ℕ) {a : ℝ} (ha : 0 < a) {L : ℕ} (hL : 2 ≤ L) :
    let T := height n
    |cutoffAverage n| ≤
      sqrt ((gridConstant + ((L : ℝ) + 1) / (a * T)) * (squareBend n a / (4 * a * T))) +
      (2 * L / (a * T) + 16 / (L : ℝ)) * (∑ z ∈ positiveZeros (2 * π * T), zeroMass z) / T := by
  intro T
  have hT : 0 < T := by dsimp [T, height]; positivity
  have hb : 0 < a * T := mul_pos ha hT
  let S := positiveZeros (2 * π * T)
  let y := log (squareCenter n)
  let c (z : ℂ) := zeroMass z * cos (z.im * y)
  let x (z : ℂ) := a * z.im / (2 * π)
  let g (k : ℤ) := gridWeight (a * T) k
  let J := gridRange (a * T) L
  let interpolated (z : ℂ) := ∑ k ∈ J, g k * cardinalKernel (x z - k)
  let test := ∑ z ∈ S, c z * interpolated z
  let weighted := ∑ z ∈ S, c z * pairWeight T z.im
  let error := 2 * L / (a * T) + 16 / (L : ℝ)
  have hcutoff : cutoffAverage n = weighted / T := by
    rw [cutoffAverage_eq_sum, show weighted / T = ∑ z ∈ S, c z * pairWeight T z.im / T
      from sum_div _ _ _]
    apply sum_congr rfl
    intro z _
    unfold c pairWeight zeroMass
    ring
  have happ (z : ℂ) (hz : z ∈ S) : |pairWeight T z.im - interpolated z| ≤ error := by
    obtain ⟨_, hz0, hzT⟩ := mem_positiveZeros.mp hz
    have hx0 : 0 ≤ x z := by dsimp [x]; positivity
    have hxT : x z ≤ a * T := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * π)).2
      calc
        a * z.im ≤ a * (2 * π * T) := mul_le_mul_of_nonneg_left hzT ha.le
        _ = a * T * (2 * π) := by ring
    have hweight : gridWeight (a * T) (x z) = pairWeight T z.im := by
      have hscale : 2 * π * x z / (a * T) = z.im / T := by
        dsimp only [x]
        field_simp [pi_ne_zero, ha.ne', hT.ne']
      simp only [gridWeight, min_eq_right hxT, max_eq_right hx0, pairWeight, hscale]
    rw [← hweight]
    exact gridWeight_approx hb hL hx0
  have herror : |weighted - test| ≤ error * ∑ z ∈ S, zeroMass z := by
    dsimp only [weighted, test]
    rw [← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun z hz ↦ ?_)
    rw [← mul_sub, abs_mul, mul_comm error]
    have hc : |c z| ≤ zeroMass z := by
      change |zeroMass z * cos (z.im * y)| ≤ _
      rw [abs_mul, abs_of_nonneg (zeroMass_nonneg z)]
      exact mul_le_of_le_one_right (zeroMass_nonneg z) (abs_cos_le_one _)
    exact mul_le_mul hc (happ z hz) (abs_nonneg _) (zeroMass_nonneg z)
  let energy := cardinalEnergy S c x
  let gridCost := gridConstant * (a * T) + L + 1
  have hgrid := gridWeight_sq_sum hb L
  have hgrid0 : 0 ≤ gridCost :=
    (sum_nonneg fun k _ ↦ sq_nonneg (g k)).trans hgrid
  have henergy : energy ≤ squareBend n a / (4 * a ^ 2) := by
    rw [le_div_iff₀ (by positivity : 0 < 4 * a ^ 2), mul_comm energy]
    exact cardinalEnergy_le_bend S zeroMass Complex.im y ha
  have htest : |test / T| ≤
      sqrt ((gridConstant + ((L : ℝ) + 1) / (a * T)) * (squareBend n a / (4 * a * T))) := by
    apply abs_le_sqrt
    rw [div_pow]
    calc
      test ^ 2 / T ^ 2 ≤ (energy * ∑ k ∈ J, g k ^ 2) / T ^ 2 :=
        div_le_div_of_nonneg_right (cardinalEnergy_test S c x J g) (sq_nonneg T)
      _ ≤ (energy * gridCost) / T ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgrid
          (cardinalEnergy_nonneg S c x)) (sq_nonneg T)
      _ ≤ (squareBend n a / (4 * a ^ 2) * gridCost) / T ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right henergy hgrid0) (sq_nonneg T)
      _ = _ := by
        dsimp only [gridCost]
        field_simp [ha.ne', hT.ne']
        ring
  rw [hcutoff, show weighted / T = test / T + (weighted - test) / T by ring]
  refine (abs_add_le _ _).trans (add_le_add htest ?_)
  rw [abs_div, abs_of_pos hT]
  exact div_le_div_of_nonneg_right herror hT.le

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.cutoffAverage_le_bend' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.cutoffAverage_le_bend
