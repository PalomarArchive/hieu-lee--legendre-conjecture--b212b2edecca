module

public import LegendreConjecture.HalfIntegerPhase
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! The finite-window average of a half-integer sine sum nearly reverses sign after a shift. -/

public section

namespace LegendreConjecture.OrbitResonance

open Finset
open scoped Interval

private theorem abs_integral_sin_shift_sub_le (k : ℕ) (u shift a b : ℝ)
    (hphase : ∀ t : ℝ, |Real.cos ((t + shift) * u) - (-1 : ℝ) ^ k * Real.cos (t * u)| ≤
      2 * Real.pi * (k : ℝ) * u ^ 2) :
    |∫ t in a..b, Real.sin ((t + shift) * u) / (Real.pi * u) -
      (-1 : ℝ) ^ k * (Real.sin (t * u) / (Real.pi * u))| ≤
        min (4 * (k : ℝ)) (4 / (Real.pi * u ^ 2)) := by
  by_cases hu : u = 0
  · simp [hu]
  have hden : 0 < Real.pi * u ^ 2 := mul_pos Real.pi_pos (sq_pos_of_ne_zero hu)
  have hIntegral (d : ℝ) :
      (∫ t in a..b, Real.sin ((t + d) * u) / (Real.pi * u)) =
        (Real.cos ((a + d) * u) - Real.cos ((b + d) * u)) / (Real.pi * u ^ 2) := by
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_comp_add_right (fun t : ℝ ↦ Real.sin (t * u)),
      intervalIntegral.integral_comp_mul_right Real.sin hu, integral_sin, smul_eq_mul]
    field_simp
  have hunshifted : (∫ t in a..b, Real.sin (t * u) / (Real.pi * u)) =
      (Real.cos (a * u) - Real.cos (b * u)) / (Real.pi * u ^ 2) := by
    simpa only [add_zero] using hIntegral 0
  let E (t : ℝ) := Real.cos ((t + shift) * u) - (-1 : ℝ) ^ k * Real.cos (t * u)
  have hdiff :
      (∫ t in a..b, Real.sin ((t + shift) * u) / (Real.pi * u) -
        (-1 : ℝ) ^ k * (Real.sin (t * u) / (Real.pi * u))) =
        (E a - E b) / (Real.pi * u ^ 2) := by
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      hIntegral, hunshifted, ← mul_div_assoc, ← sub_div]
    congr 1
    dsimp [E]
    ring
  have htrivial (t : ℝ) : |E t| ≤ 2 := by
    calc
      |E t| ≤ |Real.cos ((t + shift) * u)| + |(-1 : ℝ) ^ k * Real.cos (t * u)| := abs_sub _ _
      _ = |Real.cos ((t + shift) * u)| + |Real.cos (t * u)| := by
        rw [abs_mul, abs_neg_one_pow, one_mul]
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by ring
  rw [hdiff, abs_div, abs_of_pos hden]
  apply le_min
  · apply (div_le_iff₀ hden).2
    calc
      |E a - E b| ≤ |E a| + |E b| := abs_sub _ _
      _ ≤ 2 * Real.pi * (k : ℝ) * u ^ 2 + 2 * Real.pi * (k : ℝ) * u ^ 2 :=
        add_le_add (hphase a) (hphase b)
      _ = 4 * (k : ℝ) * (Real.pi * u ^ 2) := by ring
  · apply div_le_div_of_nonneg_right _ hden.le
    calc
      |E a - E b| ≤ |E a| + |E b| := abs_sub _ _
      _ ≤ 2 + 2 := add_le_add (htrivial a) (htrivial b)
      _ = 4 := by ring

/-- After `k` half-integer shifts, the sign-adjusted window average differs from the
original by at most the sum of the individual mode bounds divided by the window length. -/
theorem abs_half_integer_window_shift_sub_le (q k : ℕ) (T : ℝ) (hT : 0 < T)
    (hx : (q : ℝ) + 1 / 2 ≤ T ^ 2) (S : Finset ℕ) (b : ℕ → ℝ)
    (hm : ∀ m ∈ S, 0 < m)
    (hlog : ∀ m ∈ S, |Real.log ((m : ℝ) / ((q : ℝ) + 1 / 2))| ≤ 1)
    (hb : ∀ m ∈ S, 0 ≤ b m) (a L : ℝ) (hL : 0 < L) :
    let x : ℝ := (q : ℝ) + 1 / 2
    let u (m : ℕ) := T * Real.log ((m : ℝ) / x)
    let P := 2 * Real.pi * x / T
    |(∫ t in a..a + L,
      (∑ m ∈ S, b m * Real.sin ((t + (k : ℝ) * P) * u m) / (Real.pi * u m)) -
        (-1 : ℝ) ^ k * (∑ m ∈ S, b m * Real.sin (t * u m) / (Real.pi * u m))) / L| ≤
      (∑ m ∈ S, b m * min (4 * (k : ℝ)) (4 / (Real.pi * (u m) ^ 2))) / L := by
  intro x u P
  let f (m : ℕ) (t : ℝ) := Real.sin ((t + (k : ℝ) * P) * u m) / (Real.pi * u m) -
    (-1 : ℝ) ^ k * (Real.sin (t * u m) / (Real.pi * u m))
  have hsum (t : ℝ) :
      (∑ m ∈ S, b m * Real.sin ((t + (k : ℝ) * P) * u m) / (Real.pi * u m)) -
        (-1 : ℝ) ^ k * (∑ m ∈ S, b m * Real.sin (t * u m) / (Real.pi * u m)) =
          ∑ m ∈ S, b m * f m t := by
    simp only [f, mul_sub, mul_div_assoc, mul_left_comm, mul_sum, sum_sub_distrib]
  simp_rw [hsum]
  rw [abs_div, abs_of_pos hL, intervalIntegral.integral_finsetSum]
  · refine div_le_div_of_nonneg_right ?_ hL.le
    simp only [intervalIntegral.integral_const_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hmS ↦ ?_)
    rw [abs_mul, abs_of_nonneg (hb m hmS)]
    exact mul_le_mul_of_nonneg_left
      (abs_integral_sin_shift_sub_le k (u m) ((k : ℝ) * P) a (a + L)
        (abs_cos_half_integer_shift_sub_le q m k T hT (hm m hmS) hx (hlog m hmS))) (hb m hmS)
  · intro m _
    exact (show Continuous (fun t : ℝ ↦ b m * f m t) by dsimp [f]; fun_prop).intervalIntegrable _ _

end LegendreConjecture.OrbitResonance

/-- info: 'LegendreConjecture.OrbitResonance.abs_half_integer_window_shift_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OrbitResonance.abs_half_integer_window_shift_sub_le
