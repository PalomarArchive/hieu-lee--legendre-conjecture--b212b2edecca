module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integral and support bounds for the one-sided sine kernel. -/

@[expose] public section

namespace LegendreConjecture.OneSidedZeros

open Real

private theorem integral_sin_mul_frequency {v : ℝ} (hv : v ≠ 0) :
    (∫ t in (0 : ℝ)..2 * π, sin (t * v)) = (1 - cos (2 * π * v)) / v := by
  rw [intervalIntegral.integral_comp_mul_right sin hv, integral_sin]
  simp [div_eq_mul_inv, mul_comm]

theorem integral_oneSidedKernel_eq_of_ne {u : ℝ} (hu : u ≠ 0) (h : u ^ 2 ≠ 1) :
    (∫ t in (0 : ℝ)..2 * π, ((1 - cos t) / (2 * π)) * ((t / π) * sinc (t * u))) =
      (1 - cos (2 * π * u)) / (2 * π ^ 2 * u ^ 2 * (1 - u ^ 2)) := by
  have hfactor : (u + 1) * (u - 1) ≠ 0 := by
    rw [show (u + 1) * (u - 1) = u ^ 2 - 1 by ring]
    exact sub_ne_zero.mpr h
  obtain ⟨hp, hm⟩ := mul_ne_zero_iff.mp hfactor
  have hcos_add : cos (2 * π * (u + 1)) = cos (2 * π * u) := by
    rw [mul_add, mul_one, cos_add_two_pi]
  have hcos_sub : cos (2 * π * (u - 1)) = cos (2 * π * u) := by
    rw [mul_sub, mul_one, cos_sub_two_pi]
  have hsin (v : ℝ) : Continuous (fun t : ℝ ↦ sin (t * v)) := by fun_prop
  calc
    _ = ∫ t in (0 : ℝ)..2 * π,
        (sin (t * u) - (sin (t * (u + 1)) + sin (t * (u - 1))) / 2) /
          (2 * π ^ 2 * u) := by
      congr 1
      funext t
      by_cases ht : t = 0
      · simp [ht]
      have hproduct : sin (t * (u + 1)) + sin (t * (u - 1)) =
          2 * sin (t * u) * cos t := by
        rw [sin_add_sin,
          show (t * (u + 1) + t * (u - 1)) / 2 = t * u by ring,
          show (t * (u + 1) - t * (u - 1)) / 2 = t by ring]
      rw [hproduct, sinc_of_ne_zero (mul_ne_zero ht hu)]
      field_simp [pi_ne_zero, ht, hu]
    _ = _ := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub,
        intervalIntegral.integral_div, intervalIntegral.integral_add,
        integral_sin_mul_frequency hu, integral_sin_mul_frequency hp,
        integral_sin_mul_frequency hm, hcos_add, hcos_sub]
      · field_simp [pi_ne_zero, hu, hp, hm, sub_ne_zero.mpr h.symm]
        ring
      · exact (hsin (u + 1)).intervalIntegrable _ _
      · exact (hsin (u - 1)).intervalIntegrable _ _
      · exact (hsin u).intervalIntegrable _ _
      · exact (((hsin (u + 1)).add (hsin (u - 1))).div_const _).intervalIntegrable _ _

theorem integral_oneSidedKernel_eq (u : ℝ) (hu : 1 < |u|) :
    (∫ t in (0 : ℝ)..2 * π, ((1 - cos t) / (2 * π)) * ((t / π) * sinc (t * u))) =
      (1 - cos (2 * π * u)) / (2 * π ^ 2 * u ^ 2 * (1 - u ^ 2)) := by
  have hu_sq : 1 < u ^ 2 := (one_lt_sq_iff_one_lt_abs u).2 hu
  have hu0 : u ≠ 0 := by intro h; subst u; norm_num at hu_sq
  exact integral_oneSidedKernel_eq_of_ne hu0 (ne_of_gt hu_sq)

theorem integral_oneSidedKernel_nonpos (u : ℝ) (hu : 1 < |u|) :
    (∫ t in (0 : ℝ)..2 * π, ((1 - cos t) / (2 * π)) * ((t / π) * sinc (t * u))) ≤ 0 := by
  have hu_sq : 1 < u ^ 2 := (one_lt_sq_iff_one_lt_abs u).2 hu
  rw [integral_oneSidedKernel_eq u hu]
  exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (cos_le_one _))
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hu_sq.le))

theorem integral_oneSidedWeight_moment :
    (∫ t in (0 : ℝ)..2 * π, t * ((1 - cos t) / (2 * π))) = π := by
  have hcos : (∫ t in (0 : ℝ)..2 * π, t * cos t) = 0 := by
    change (∫ t in (0 : ℝ)..2 * π, id t * cos t) = 0
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := id) (v := sin) (u' := fun _ ↦ 1) (v' := cos)
      continuous_id.continuousOn continuous_sin.continuousOn
      (fun x _ ↦ hasDerivAt_id x) (fun x _ ↦ hasDerivAt_sin x)
      (continuous_const.intervalIntegrable _ _) (continuous_cos.intervalIntegrable _ _)]
    simp [integral_sin]
  calc
    _ = ∫ t in (0 : ℝ)..2 * π, (t - t * cos t) / (2 * π) := by
      congr 1
      funext t
      rw [← mul_div_assoc, mul_sub, mul_one]
    _ = π := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub, integral_id, hcos]
      · field_simp [pi_ne_zero]
        ring
      · exact continuous_id.intervalIntegrable _ _
      · exact (continuous_id.mul continuous_cos).intervalIntegrable _ _

theorem integral_oneSidedKernel_le_one (u : ℝ) :
    (∫ t in (0 : ℝ)..2 * π, ((1 - cos t) / (2 * π)) * ((t / π) * sinc (t * u))) ≤ 1 := by
  have hweight : Continuous (fun t : ℝ ↦ (1 - cos t) / (2 * π)) := by fun_prop
  calc
    _ ≤ ∫ t in (0 : ℝ)..2 * π, (t * ((1 - cos t) / (2 * π))) / π := by
      apply intervalIntegral.integral_mono_on (by positivity)
      · exact (hweight.mul ((continuous_id.div_const π).mul
          (continuous_sinc.comp (continuous_id.mul_const u)))).intervalIntegrable _ _
      · exact ((continuous_id.mul hweight).div_const π).intervalIntegrable _ _
      · intro t ht
        have ht0 : 0 ≤ t := ht.1
        have hw : 0 ≤ (1 - cos t) / (2 * π) :=
          div_nonneg (sub_nonneg.mpr (cos_le_one _)) (by positivity)
        calc
          _ ≤ ((1 - cos t) / (2 * π)) * (t / π * 1) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (sinc_le_one (t * u)) (div_nonneg ht0 pi_pos.le)) hw
          _ = _ := by rw [mul_one, ← mul_div_assoc, mul_comm t]
    _ = 1 := by
      rw [intervalIntegral.integral_div, integral_oneSidedWeight_moment, div_self pi_ne_zero]

theorem one_lt_abs_logOffset_of_outside {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hout : m ≤ n ^ 2 ∨ (n + 1) ^ 2 ≤ m) :
    1 < |((n : ℝ) + 2) * (log m - log ((n : ℝ) ^ 2 + n + 1 / 2))| := by
  let c : ℝ := (n : ℝ) ^ 2 + n + 1 / 2
  let b : ℝ := ((n : ℝ) + 1) ^ 2
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hc : 0 < c := by dsimp [c]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hb_gap : b - c = (n : ℝ) + 1 / 2 := by dsimp [b, c]; ring
  have hcb : c ≤ b := by linarith
  have hh : 0 < (n : ℝ) + 2 := by positivity
  have hgap : 1 < ((n : ℝ) + 2) * (((n : ℝ) + 1 / 2) / b) := by
    rw [← mul_div_assoc, lt_div_iff₀ hb, one_mul]
    dsimp [b]
    nlinarith only [hnR]
  change 1 < |((n : ℝ) + 2) * (log m - log c)|
  rcases hout with hlo | hhi
  · have hloR : (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hlo
    have hlog := log_le_sub_one_of_pos (div_pos hmR hc)
    rw [log_div hmR.ne' hc.ne'] at hlog
    have hratio : ((n : ℝ) + 1 / 2) / b ≤ 1 - (m : ℝ) / c := by
      calc
        _ ≤ ((n : ℝ) + 1 / 2) / c := div_le_div_of_nonneg_left (by positivity) hc hcb
        _ ≤ (c - (m : ℝ)) / c := by
          apply div_le_div_of_nonneg_right _ hc.le
          dsimp [c]
          linarith
        _ = _ := by rw [sub_div, div_self hc.ne']
    have hbound := mul_le_mul_of_nonneg_left
      (show ((n : ℝ) + 1 / 2) / b ≤ -(log m - log c) by linarith) hh.le
    rw [mul_neg] at hbound
    exact (hgap.trans_le hbound).trans_le (neg_le_abs _)
  · have hhiR : b ≤ (m : ℝ) := by dsimp [b]; exact_mod_cast hhi
    have hlog := log_le_sub_one_of_pos (div_pos hc hmR)
    rw [log_div hc.ne' hmR.ne'] at hlog
    have hratio : ((n : ℝ) + 1 / 2) / b ≤ 1 - c / (m : ℝ) := by
      rw [← hb_gap, sub_div, div_self hb.ne']
      exact sub_le_sub_left (div_le_div_of_nonneg_left hc.le hb hhiR) 1
    have hbound := mul_le_mul_of_nonneg_left
      (show ((n : ℝ) + 1 / 2) / b ≤ log m - log c by linarith) hh.le
    exact (hgap.trans_le hbound).trans_le (le_abs_self _)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.integral_oneSidedKernel_eq_of_ne' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.integral_oneSidedKernel_eq_of_ne

/-- info: 'LegendreConjecture.OneSidedZeros.integral_oneSidedKernel_eq' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.integral_oneSidedKernel_eq

/-- info: 'LegendreConjecture.OneSidedZeros.integral_oneSidedKernel_nonpos' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.integral_oneSidedKernel_nonpos

/-- info: 'LegendreConjecture.OneSidedZeros.integral_oneSidedWeight_moment' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.integral_oneSidedWeight_moment

/-- info: 'LegendreConjecture.OneSidedZeros.integral_oneSidedKernel_le_one' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.integral_oneSidedKernel_le_one

/-- info: 'LegendreConjecture.OneSidedZeros.one_lt_abs_logOffset_of_outside' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.one_lt_abs_logOffset_of_outside
