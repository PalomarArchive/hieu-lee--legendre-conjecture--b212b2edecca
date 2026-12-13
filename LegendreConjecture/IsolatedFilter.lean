module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An even sinc filter with a uniform quadratic lower bound away from its two zeros. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.PrimePowerFilter

open Real

/-- The unnormalized sinc filter with zeros at `1` and `-1`. -/
def isolatedFilter (r : ℝ) : ℝ :=
  1 + sinc (π * r) + (3 * π / 2) * sinc (3 * π * r / 2)

theorem isolatedFilter_even : Function.Even isolatedFilter := by
  intro r
  simp [isolatedFilter, mul_neg, neg_div]

private theorem mul_isolatedFilter {r : ℝ} (hr : 0 < r) :
    r * isolatedFilter r = r + sin (π * r) / π + sin (3 * π * r / 2) := by
  rw [isolatedFilter, sinc_of_ne_zero (by positivity : π * r ≠ 0),
    sinc_of_ne_zero (by positivity : 3 * π * r / 2 ≠ 0)]
  field_simp [hr.ne', pi_ne_zero]

private theorem mul_isolatedFilter_shifted {r : ℝ} (hr : 0 < r) :
    r * isolatedFilter r =
      (r - 1) - sin (π * (r - 1)) / π + (1 - cos (3 * π * (r - 1) / 2)) := by
  rw [mul_isolatedFilter hr,
    show π * (r - 1) = π * r - π by ring, sin_sub_pi,
    show 3 * π * r / 2 = (3 * π * (r - 1) / 2 + π / 2) + π by ring,
    sin_add_pi, sin_add_pi_div_two]
  ring

@[simp] theorem isolatedFilter_one : isolatedFilter 1 = 0 := by
  simpa using mul_isolatedFilter_shifted (r := 1) (by norm_num)

private theorem sinc_nonneg_of_nonneg_of_le_pi {x : ℝ} (hx : 0 ≤ x) (hπ : x ≤ π) :
    0 ≤ sinc x := by
  obtain rfl | hx := hx.eq_or_lt
  · simp
  rw [sinc_of_ne_zero hx.ne']
  exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.le hπ) hx.le

private theorem isolatedFilter_lower_bound_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    (1 / 10 : ℝ) * min 1 ((r - 1) ^ 2) ≤ isolatedFilter r := by
  have hmin : (1 / 10 : ℝ) * min 1 ((r - 1) ^ 2) ≤ 1 / 10 := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (min_le_left 1 ((r - 1) ^ 2))
      (by norm_num : (0 : ℝ) ≤ 1 / 10)
  by_cases hsmall : r ≤ 2 / 3
  · have hfirst : 0 ≤ sinc (π * r) :=
      sinc_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [mul_nonneg pi_pos.le (show 0 ≤ 1 - r by linarith)])
    have hsecond : 0 ≤ sinc (3 * π * r / 2) :=
      sinc_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr hsmall)])
    exact hmin.trans (by
      unfold isolatedFilter
      linarith [mul_nonneg (by positivity : 0 ≤ 3 * π / 2) hsecond])
  have hrpos : 0 < r := by linarith
  by_cases hmiddle : r ≤ 5 / 3
  · have hd : |r - 1| ≤ 2 / 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hangle : |3 * π * (r - 1) / 2| ≤ π := by
      rw [abs_div, abs_mul, abs_mul, abs_of_nonneg pi_pos.le]
      norm_num
      nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr hd)]
    have hcos : (9 / 2 : ℝ) * (r - 1) ^ 2 ≤ 1 - cos (3 * π * (r - 1) / 2) := by
      have hc := cos_le_one_sub_mul_cos_sq hangle
      rw [show 2 / π ^ 2 * (3 * π * (r - 1) / 2) ^ 2 = 9 / 2 * (r - 1) ^ 2 by
        field_simp [pi_ne_zero]
        ring] at hc
      linarith
    have hsin : -((r - 1) ^ 2) ≤ (r - 1) - sin (π * (r - 1)) / π := by
      by_cases hright : 1 ≤ r
      · have hs : sin (π * (r - 1)) / π ≤ r - 1 := (div_le_iff₀ pi_pos).2 (by
          rw [mul_comm (r - 1) π]
          exact Real.sin_le (mul_nonneg pi_pos.le (sub_nonneg.mpr hright)))
        linarith [sq_nonneg (r - 1)]
      · have hd0 : 0 ≤ 1 - r := by linarith
        have hd1 : 1 - r ≤ 1 / 3 := by linarith
        have hpi2 : π ^ 2 ≤ 16 := by
          calc
            π ^ 2 ≤ (4 : ℝ) ^ 2 := pow_le_pow_left₀ pi_pos.le pi_le_four 2
            _ = 16 := by norm_num
        have hcubic : π ^ 2 * (1 - r) ^ 3 / 6 ≤ (r - 1) ^ 2 := by
          have hcoef : π ^ 2 * (1 - r) ≤ 6 := calc
            π ^ 2 * (1 - r) ≤ 16 * (1 - r) := mul_le_mul_of_nonneg_right hpi2 hd0
            _ ≤ 6 := by linarith
          nlinarith [mul_le_mul_of_nonneg_right hcoef (sq_nonneg (1 - r))]
        have hs : (1 - r) - π ^ 2 * (1 - r) ^ 3 / 6 ≤ sin (π * (1 - r)) / π := by
          apply (le_div_iff₀ pi_pos).2
          convert sin_ge_sub_cube (mul_nonneg pi_pos.le hd0) using 1
          ring
        rw [show π * (r - 1) = -(π * (1 - r)) by ring, sin_neg, neg_div]
        linarith
    apply (mul_le_mul_iff_right₀ hrpos).mp
    rw [mul_isolatedFilter_shifted hrpos]
    calc
      r * ((1 / 10 : ℝ) * min 1 ((r - 1) ^ 2)) ≤ r * ((1 / 10 : ℝ) * (r - 1) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) hr
      _ ≤ (r - 1) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right (show r / 10 ≤ 1 by linarith) (sq_nonneg (r - 1))]
      _ ≤ _ := by linarith [sq_nonneg (r - 1)]
  · have hfirst : -(1 / 3 : ℝ) ≤ sin (π * r) / π := by
      apply (le_div_iff₀ pi_pos).2
      linarith [pi_gt_three, neg_one_le_sin (π * r)]
    have htail : (1 / 5 : ℝ) ≤ isolatedFilter r := by
      apply (mul_le_mul_iff_right₀ hrpos).mp
      rw [mul_isolatedFilter hrpos]
      linarith [neg_one_le_sin (3 * π * r / 2)]
    exact hmin.trans ((by norm_num : (1 / 10 : ℝ) ≤ 1 / 5).trans htail)

/-- The filter is bounded below by a quadratic in the distance to `{−1, 1}`,
with the quadratic capped at distance one. -/
theorem isolatedFilter_lower_bound (r : ℝ) :
    (1 / 10 : ℝ) * min 1 ((|r| - 1) ^ 2) ≤ isolatedFilter r := by
  have h := isolatedFilter_lower_bound_of_nonneg (abs_nonneg r)
  rcases le_total 0 r with hr | hr
  · simpa only [abs_of_nonneg hr] using h
  · simpa only [abs_of_nonpos hr, isolatedFilter_even r] using h

theorem isolatedFilter_pos_iff (r : ℝ) : 0 < isolatedFilter r ↔ r ≠ 1 ∧ r ≠ -1 := by
  constructor
  · intro h
    constructor
    · rintro rfl
      simp only [isolatedFilter_one, lt_self_iff_false] at h
    · rintro rfl
      simp only [isolatedFilter_even 1, isolatedFilter_one, lt_self_iff_false] at h
  · rintro ⟨hpos, hneg⟩
    have hd : |r| - 1 ≠ 0 := by
      intro h
      have heq : |r| = |(1 : ℝ)| := by simpa only [abs_one] using sub_eq_zero.mp h
      exact (abs_eq_abs.mp heq).elim hpos hneg
    exact (mul_pos (by norm_num : (0 : ℝ) < 1 / 10)
      (lt_min zero_lt_one (sq_pos_of_ne_zero hd))).trans_le (isolatedFilter_lower_bound r)

end LegendreConjecture.PrimePowerFilter

/-- info: 'LegendreConjecture.PrimePowerFilter.isolatedFilter_even' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.PrimePowerFilter.isolatedFilter_even

/-- info: 'LegendreConjecture.PrimePowerFilter.isolatedFilter_one' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.PrimePowerFilter.isolatedFilter_one

/-- info: 'LegendreConjecture.PrimePowerFilter.isolatedFilter_lower_bound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.PrimePowerFilter.isolatedFilter_lower_bound

/-- info: 'LegendreConjecture.PrimePowerFilter.isolatedFilter_pos_iff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.PrimePowerFilter.isolatedFilter_pos_iff
