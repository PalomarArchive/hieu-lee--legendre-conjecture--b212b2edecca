module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A logarithmic Fourier mode anchored at a half-integer nearly changes sign after
one period shift. The phase error is quadratic in its frequency. -/

public section

namespace LegendreConjecture.OrbitResonance

private theorem half_integer_phase_error (q m k : ℕ) (T : ℝ) (hT : 0 < T) (hm : 0 < m)
    (hx : (q : ℝ) + 1 / 2 ≤ T ^ 2) (hlog : |Real.log ((m : ℝ) / ((q : ℝ) + 1 / 2))| ≤ 1)
    (t : ℝ) :
    let x : ℝ := (q : ℝ) + 1 / 2
    let z := Real.log ((m : ℝ) / x)
    let u := T * z
    let P := 2 * Real.pi * x / T
    ∃ n : ℤ, |t * u + (k : ℝ) * Real.pi + (n : ℝ) * (2 * Real.pi) -
      (t + (k : ℝ) * P) * u| ≤ 2 * Real.pi * (k : ℝ) * u ^ 2 := by
  intro x z u P
  let n : ℤ := (k : ℤ) * ((m : ℤ) - (q : ℤ) - 1)
  refine ⟨n, ?_⟩
  have hxpos : 0 < x := by dsimp [x]; positivity
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
  have hlinear : x * Real.exp z = (m : ℝ) := by
    dsimp [z]
    rw [Real.exp_log (div_pos hmpos hxpos), mul_div_cancel₀ _ hxpos.ne']
  have hPu : P * u = 2 * Real.pi * x * z := by
    dsimp [P, u]
    rw [← mul_assoc, div_mul_cancel₀ _ hT.ne']
  have hn : (n : ℝ) = (k : ℝ) * ((m : ℝ) - (q : ℝ) - 1) := by
    simp [n]
  have hcenter : (k : ℝ) * Real.pi + (n : ℝ) * (2 * Real.pi) =
      2 * Real.pi * (k : ℝ) * (x * Real.exp z - x) := by
    rw [hn, hlinear]
    dsimp [x]
    ring
  have herror : t * u + (k : ℝ) * Real.pi + (n : ℝ) * (2 * Real.pi) -
      (t + (k : ℝ) * P) * u =
      (2 * Real.pi * (k : ℝ) * x) * (Real.exp z - 1 - z) := by
    rw [add_assoc (t * u), hcenter, add_mul t ((k : ℝ) * P) u, mul_assoc (k : ℝ) P u, hPu]
    ring
  have hfactor : 0 ≤ 2 * Real.pi * (k : ℝ) := by positivity
  have hscale : x * z ^ 2 ≤ u ^ 2 := by
    change x * z ^ 2 ≤ (T * z) ^ 2
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg z)
  calc
    _ = (2 * Real.pi * (k : ℝ) * x) * |Real.exp z - 1 - z| := by
      rw [herror, abs_mul, abs_of_nonneg (mul_nonneg hfactor hxpos.le)]
    _ ≤ (2 * Real.pi * (k : ℝ) * x) * z ^ 2 :=
      mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_sub_id_le hlog) (mul_nonneg hfactor hxpos.le)
    _ = (2 * Real.pi * (k : ℝ)) * (x * z ^ 2) := by ring
    _ ≤ (2 * Real.pi * (k : ℝ)) * u ^ 2 := mul_le_mul_of_nonneg_left hscale hfactor

/-- After `k` shifts by `2πx/T`, a sine mode with logarithmic frequency `u` is
within `2πku²` of its initial value multiplied by `(-1)^k`. -/
theorem abs_sin_half_integer_shift_sub_le (q m k : ℕ) (T : ℝ) (hT : 0 < T) (hm : 0 < m)
    (hx : (q : ℝ) + 1 / 2 ≤ T ^ 2) (hlog : |Real.log ((m : ℝ) / ((q : ℝ) + 1 / 2))| ≤ 1)
    (t : ℝ) :
    let x : ℝ := (q : ℝ) + 1 / 2
    let u := T * Real.log ((m : ℝ) / x)
    let P := 2 * Real.pi * x / T
    |Real.sin ((t + (k : ℝ) * P) * u) - (-1 : ℝ) ^ k * Real.sin (t * u)| ≤
      2 * Real.pi * (k : ℝ) * u ^ 2 := by
  intro x u P
  obtain ⟨n, hn⟩ := half_integer_phase_error q m k T hT hm hx hlog t
  rw [← Real.sin_add_nat_mul_pi, ← Real.sin_add_int_mul_two_pi (t * u + (k : ℝ) * Real.pi) n,
    abs_sub_comm]
  exact (Real.abs_sin_sub_sin_le _ _).trans hn

/-- The same half-integer shift estimate for a cosine mode. -/
theorem abs_cos_half_integer_shift_sub_le (q m k : ℕ) (T : ℝ) (hT : 0 < T) (hm : 0 < m)
    (hx : (q : ℝ) + 1 / 2 ≤ T ^ 2) (hlog : |Real.log ((m : ℝ) / ((q : ℝ) + 1 / 2))| ≤ 1)
    (t : ℝ) :
    let x : ℝ := (q : ℝ) + 1 / 2
    let u := T * Real.log ((m : ℝ) / x)
    let P := 2 * Real.pi * x / T
    |Real.cos ((t + (k : ℝ) * P) * u) - (-1 : ℝ) ^ k * Real.cos (t * u)| ≤
      2 * Real.pi * (k : ℝ) * u ^ 2 := by
  intro x u P
  obtain ⟨n, hn⟩ := half_integer_phase_error q m k T hT hm hx hlog t
  rw [← Real.cos_add_nat_mul_pi, ← Real.cos_add_int_mul_two_pi (t * u + (k : ℝ) * Real.pi) n,
    abs_sub_comm]
  exact (Real.abs_cos_sub_cos_le _ _).trans hn

end LegendreConjecture.OrbitResonance

/-- info: 'LegendreConjecture.OrbitResonance.abs_sin_half_integer_shift_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OrbitResonance.abs_sin_half_integer_shift_sub_le

/-- info: 'LegendreConjecture.OrbitResonance.abs_cos_half_integer_shift_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OrbitResonance.abs_cos_half_integer_shift_sub_le
