module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The real-space pair cutoff and the squared-integral cost of padding a block. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Real Set MeasureTheory

/-- The weight of an ordinate in the signed cutoff average. -/
@[expose] noncomputable def pairWeight (T x : ℝ) : ℝ :=
  (2 * π - x / T + sin (x / T)) / (2 * π)

/-- The cutoff weight on the block enlarged by `H / 10000` at both ends. -/
@[expose] noncomputable def paddedWeight (T H : ℝ) : ℝ → ℝ :=
  (Icc (H - H / 10000) (2 * H + H / 10000)).indicator (pairWeight T)

variable {T H : ℝ}

theorem continuous_pairWeight (T : ℝ) : Continuous (pairWeight T) := by
  unfold pairWeight
  fun_prop

private theorem pairWeight_abs_le_of_le_four_pi (hT : 0 < T) {x : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 4 * π * T) : |pairWeight T x| ≤ 2 := by
  have hlo : 0 ≤ x / T := div_nonneg hx hT.le
  have hhi : x / T ≤ 4 * π := (div_le_iff₀ hT).mpr hx'
  have hlinear : |2 * π - x / T| ≤ 2 * π := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [pairWeight, abs_div, abs_of_pos (show 0 < 2 * π by positivity),
    div_le_iff₀ (show 0 < 2 * π by positivity)]
  linarith only [abs_add_le (2 * π - x / T) (sin (x / T)), hlinear,
    abs_sin_le_one (x / T), pi_gt_three]

theorem pairWeight_abs_le (hT : 0 < T) {x : ℝ} (hx : 0 ≤ x)
    (hx' : x ≤ 2 * π * T) : |pairWeight T x| ≤ 2 :=
  pairWeight_abs_le_of_le_four_pi hT hx
    (hx'.trans (mul_le_mul_of_nonneg_right (by linarith [pi_pos]) hT.le))

theorem paddedWeight_eq (hH : 0 < H) {x : ℝ} (hx : H < x) (hx' : x ≤ 2 * H) :
    paddedWeight T H x = pairWeight T x :=
  indicator_of_mem (mem_Icc.mpr ⟨by linarith, by linarith⟩) _

/-- The padding controls the change in weight relative to any point of the block. -/
theorem paddedWeight_approx (hT : 0 < T) (hH : 0 < H) (ht : H ≤ π * T)
    {y : ℝ} (hy : H < y) (hy' : y ≤ 2 * H) (x : ℝ) :
    |paddedWeight T H x - paddedWeight T H y| ≤ (20004 / H) * |x - y| := by
  rw [paddedWeight_eq hH hy hy']
  by_cases hx : x ∈ Icc (H - H / 10000) (2 * H + H / 10000)
  · rw [paddedWeight, indicator_of_mem hx]
    have hdiff : pairWeight T x - pairWeight T y =
        ((sin (x / T) - sin (y / T)) - (x - y) / T) / (2 * π) := by
      unfold pairWeight
      ring
    have hdenom : 0 < 2 * π := by positivity
    rw [hdiff, abs_div, abs_of_pos hdenom]
    calc
      _ ≤ (2 * |(x - y) / T|) / (2 * π) := by
        apply div_le_div_of_nonneg_right _ hdenom.le
        have hsin := abs_sin_sub_sin_le (x / T) (y / T)
        rw [← sub_div] at hsin
        linarith only [hsin, abs_sub (sin (x / T) - sin (y / T)) ((x - y) / T)]
      _ = |x - y| / (π * T) := by rw [abs_div, abs_of_pos hT]; ring
      _ ≤ |x - y| / H := div_le_div_of_nonneg_left (abs_nonneg _) hH ht
      _ ≤ (20004 / H) * |x - y| := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hH]
        linarith only [abs_nonneg (x - y)]
  · rw [paddedWeight, indicator_of_notMem hx, zero_sub, abs_neg]
    simp only [mem_Icc, not_and_or, not_le] at hx
    have hgap : H / 10000 ≤ |x - y| := by
      rcases hx with hx | hx
      · linarith only [hy, hx, neg_le_abs (x - y)]
      · linarith only [hy', hx, le_abs_self (x - y)]
    calc
      _ ≤ 2 := pairWeight_abs_le hT (by linarith) (by linarith only [hy', ht])
      _ ≤ (20004 / H) * |x - y| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hH]
        linarith only [hgap, hH]

private theorem paddedWeight_sq (T H : ℝ) :
    (fun x ↦ paddedWeight T H x ^ 2) =
      (Icc (H - H / 10000) (2 * H + H / 10000)).indicator
        (fun x ↦ pairWeight T x ^ 2) := by
  funext x
  by_cases hx : x ∈ Icc (H - H / 10000) (2 * H + H / 10000) <;>
    simp [paddedWeight, hx]

theorem integrable_paddedWeight_sq (T H : ℝ) : Integrable (fun x ↦ paddedWeight T H x ^ 2) := by
  rw [paddedWeight_sq]
  exact ((continuous_pairWeight T).pow 2).integrableOn_Icc.integrable_indicator measurableSet_Icc

/-- Each shoulder contributes at most four times its length to the squared integral. -/
theorem integral_paddedWeight_sq_le (hT : 0 < T) (hH : 0 < H) (ht : H ≤ π * T) :
    (∫ x : ℝ, paddedWeight T H x ^ 2) ≤ (∫ x in H..2 * H, pairWeight T x ^ 2) + H / 1000 := by
  let a := H - H / 10000
  let b := 2 * H + H / 10000
  let f (x : ℝ) := pairWeight T x ^ 2
  have ha : a ≤ H := by dsimp [a]; linarith
  have hm : H ≤ 2 * H := by linarith
  have hb : 2 * H ≤ b := by dsimp [b]; linarith
  have hf (u v : ℝ) : IntervalIntegrable f volume u v :=
    ((continuous_pairWeight T).pow 2).intervalIntegrable u v
  have hbound (u v : ℝ) (hu : a ≤ u) (hv : v ≤ b) (huv : u ≤ v) :
      (∫ x in u..v, f x) ≤ (v - u) * 4 := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_on huv (hf u v) (continuous_const.intervalIntegrable u v)
    intro x hx
    have hx0 : 0 ≤ x := by
      have := hu.trans hx.1
      dsimp [a] at this
      linarith
    have hx4 : x ≤ 4 * π * T := by
      have := hx.2.trans hv
      dsimp [b] at this
      linarith only [this, ht, hH]
    rw [show f x = |pairWeight T x| ^ 2 from (sq_abs _).symm, show (4 : ℝ) = 2 ^ 2 by norm_num]
    exact pow_le_pow_left₀ (abs_nonneg _) (pairWeight_abs_le_of_le_four_pi hT hx0 hx4) 2
  have hwhole : (∫ x : ℝ, paddedWeight T H x ^ 2) = ∫ x in a..b, f x := by
    rw [paddedWeight_sq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (ha.trans (hm.trans hb))]
  rw [hwhole, ← intervalIntegral.integral_add_adjacent_intervals (hf a (2 * H)) (hf (2 * H) b),
    ← intervalIntegral.integral_add_adjacent_intervals (hf a H) (hf H (2 * H))]
  change _ ≤ (∫ x in H..2 * H, f x) + H / 1000
  have hleft := hbound a H le_rfl (hm.trans hb) ha
  have hright := hbound (2 * H) b (ha.trans hm) le_rfl hb
  dsimp only [a, b] at hleft hright
  linarith only [hleft, hright, hH]

private theorem integral_pairWeight_sq (hT : 0 < T) :
    (∫ x in (0 : ℝ)..2 * π * T, pairWeight T x ^ 2) = T * (2 * π / 3 + 5 / (4 * π)) := by
  let A := 2 * π
  let F (x : ℝ) := (-(A - x) ^ 3 / 3 - 2 * (A - x) * cos x - 2 * sin x +
    x / 2 - sin x * cos x / 2) / A ^ 2
  have hF (x : ℝ) : HasDerivAt F (pairWeight 1 x ^ 2) x := by
    have hId := hasDerivAt_id x
    have hLin := (hasDerivAt_const x A).sub hId
    have hCube := (hLin.pow 3).neg.div_const 3
    have hCross := (hLin.const_mul 2).mul (hasDerivAt_cos x)
    have hSin := (hasDerivAt_sin x).const_mul 2
    have hSinCos := ((hasDerivAt_sin x).mul (hasDerivAt_cos x)).div_const 2
    convert (((((hCube.sub hCross).sub hSin).add (hId.div_const 2)).sub hSinCos).div_const (A ^ 2))
      using 1
    · rfl
    · rw [pairWeight, div_one, div_pow]
      change (A - x + sin x) ^ 2 / A ^ 2 = _
      apply congrArg (fun z : ℝ ↦ z / A ^ 2)
      simp only [Pi.sub_apply, id_eq]
      norm_num
      nlinarith only [sin_sq_add_cos_sq x]
  have hunit : (∫ x in (0 : ℝ)..A, pairWeight 1 x ^ 2) = 2 * π / 3 + 5 / (4 * π) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x)
      (((continuous_pairWeight 1).pow 2).intervalIntegrable _ _)]
    simp only [F, A, sub_self, zero_pow (by decide : 3 ≠ 0), neg_zero, zero_div, mul_zero,
      sin_two_pi, cos_two_pi, sin_zero, cos_zero, sub_zero, zero_add, mul_one]
    field_simp [pi_ne_zero]
    ring
  have hscale (x : ℝ) : pairWeight T x = pairWeight 1 (x / T) := by simp [pairWeight]
  simp_rw [hscale]
  change (∫ x in (0 : ℝ)..A * T, (fun y ↦ pairWeight 1 y ^ 2) (x / T)) = _
  rw [intervalIntegral.integral_comp_div (fun y ↦ pairWeight 1 y ^ 2) hT.ne', zero_div,
    mul_div_cancel_right₀ _ hT.ne', smul_eq_mul, hunit]

/-- The squared cutoff weight has integral at most `5T/2` on its full range. -/
theorem integral_pairWeight_sq_le (hT : 0 < T) :
    (∫ x in (0 : ℝ)..2 * π * T, pairWeight T x ^ 2) ≤ (5 / 2 : ℝ) * T := by
  rw [integral_pairWeight_sq hT, mul_comm (5 / 2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ hT.le
  have hrecip : 5 / (4 * π) ≤ (2 / 5 : ℝ) := by
    rw [div_le_iff₀ (show 0 < 4 * π by positivity)]
    linarith only [pi_gt_d2]
  linarith only [hrecip, pi_lt_d2]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.paddedWeight_approx' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.paddedWeight_approx

/-- info: 'LegendreConjecture.OneSidedZeros.integral_paddedWeight_sq_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.integral_paddedWeight_sq_le

/-- info: 'LegendreConjecture.OneSidedZeros.integral_pairWeight_sq_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.integral_pairWeight_sq_le
