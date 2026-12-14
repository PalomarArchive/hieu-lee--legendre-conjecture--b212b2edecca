module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform finite quadrature estimate for the real part of Euler's digamma sum. -/

public section

namespace ZetaPrimeTrap

open Finset Set

private noncomputable def logRadius (y t : ℝ) : ℝ := Real.log (t ^ 2 + y ^ 2) / 2

private noncomputable def reciprocalReal (y t : ℝ) : ℝ := t / (t ^ 2 + y ^ 2)

private theorem logRadius_hasDerivAt {y : ℝ} (hy : 0 < y) (t : ℝ) :
    HasDerivAt (logRadius y) (reciprocalReal y t) t := by
  have h := (((hasDerivAt_id' t).pow 2).add_const (y ^ 2)).log
    (show t ^ 2 + y ^ 2 ≠ 0 by positivity)
  convert h.div_const 2 using 1
  · rfl
  · change t / (t ^ 2 + y ^ 2) =
      (2 : ℝ) * t ^ (2 - 1 : ℕ) * 1 / (t ^ 2 + y ^ 2) / 2
    norm_num only [Nat.reduceSub, pow_one, mul_one]
    ring

private theorem reciprocalReal_sub_le {y s t : ℝ} (hy : 1 ≤ y)
    (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ s + 1) :
    |reciprocalReal y t - reciprocalReal y s| ≤ 4 / ((s + y) * (s + y + 1)) := by
  have hy' : 0 < y := zero_lt_one.trans_le hy
  have ht' : 0 < t := hs.trans_le hst
  let A := s ^ 2 + y ^ 2
  let B := t ^ 2 + y ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hsy : 0 < s + y := by positivity
  have hty : 0 < t + y := by positivity
  have hdiff : |y ^ 2 - s * t| ^ 2 ≤ A * B := by
    rw [sq_abs]
    dsimp [A, B]
    nlinarith [mul_nonneg (sq_nonneg y) (sq_nonneg (s + t))]
  have hprod : ((s + y) * (t + y)) ^ 2 ≤ 4 * (A * B) := by
    rw [mul_pow]
    calc
      (s + y) ^ 2 * (t + y) ^ 2 ≤ (2 * A) * (2 * B) := by
        apply mul_le_mul _ _ (sq_nonneg _) (by positivity)
        · dsimp [A]; nlinarith [sq_nonneg (s - y)]
        · dsimp [B]; nlinarith [sq_nonneg (t - y)]
      _ = 4 * (A * B) := by ring
  have hcross : |y ^ 2 - s * t| * ((s + y) * (t + y)) ≤ 2 * (A * B) := by
    apply (sq_le_sq₀
      (mul_nonneg (abs_nonneg _) (mul_pos hsy hty).le)
      (show 0 ≤ 2 * (A * B) by positivity)).mp
    rw [mul_pow]
    calc
      |y ^ 2 - s * t| ^ 2 * ((s + y) * (t + y)) ^ 2 ≤
          (A * B) * (4 * (A * B)) := mul_le_mul hdiff hprod (sq_nonneg _) (by positivity)
      _ = (2 * (A * B)) ^ 2 := by ring
  have hsub : reciprocalReal y t - reciprocalReal y s =
      (t - s) * (y ^ 2 - s * t) / (A * B) := by
    change t / B - s / A = _
    field_simp [hA.ne', hB.ne']
    dsimp [A, B]
    ring
  calc
    |reciprocalReal y t - reciprocalReal y s| =
        (t - s) * |y ^ 2 - s * t| / (A * B) := by
      rw [hsub, abs_div, abs_mul, abs_of_nonneg (sub_nonneg.mpr hst),
        abs_of_pos (mul_pos hA hB)]
    _ ≤ |y ^ 2 - s * t| / (A * B) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      simpa using mul_le_mul_of_nonneg_right (show t - s ≤ 1 by linarith) (abs_nonneg _)
    _ ≤ 2 / ((s + y) * (t + y)) :=
      (div_le_div_iff₀ (mul_pos hA hB) (mul_pos hsy hty)).mpr hcross
    _ ≤ 4 / ((s + y) * (s + y + 1)) := by
      apply (div_le_div_iff₀ (mul_pos hsy hty) (by positivity)).mpr
      have hstep : s + y + 1 ≤ 2 * (t + y) := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hstep hsy.le]

private theorem logRadius_step {y s : ℝ} (hy : 1 ≤ y) (hs : 0 < s) :
    |reciprocalReal y s - (logRadius y (s + 1) - logRadius y s)| ≤
      4 / (s + y) - 4 / (s + y + 1) := by
  have hder := logRadius_hasDerivAt (zero_lt_one.trans_le hy)
  obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope (logRadius y) (reciprocalReal y)
    (show s < s + 1 by linarith)
    (fun v _ ↦ (hder v).continuousAt.continuousWithinAt) (fun v _ ↦ hder v)
  have hval : reciprocalReal y t = logRadius y (s + 1) - logRadius y s := by
    simpa only [add_sub_cancel_left, div_one] using heq
  rw [← hval, abs_sub_comm]
  refine (reciprocalReal_sub_le hy hs ht.1.le ht.2.le).trans_eq ?_
  have hsy : 0 < s + y := by linarith
  have hsy' : 0 < s + y + 1 := by positivity
  field_simp [hsy.ne', hsy'.ne']
  ring

private theorem logRadius_sub_log_bounds {y t a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlo : a ^ 2 ≤ t ^ 2 + y ^ 2) (hhi : t ^ 2 + y ^ 2 ≤ b ^ 2) :
    0 ≤ logRadius y t - Real.log a ∧ logRadius y t - Real.log a ≤ (b - a) / a := by
  have hpos : 0 < t ^ 2 + y ^ 2 := (by positivity : 0 < a ^ 2).trans_le hlo
  have hlow := Real.log_le_log (by positivity : 0 < a ^ 2) hlo
  have hhigh := Real.log_le_log hpos hhi
  norm_num only [Real.log_pow, Nat.cast_ofNat] at hlow hhigh
  have hratio := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hratio
  rw [sub_div, div_self ha.ne']
  unfold logRadius
  constructor <;> linarith

/-- The finite real reciprocal sum approximates `log n - log y` uniformly for
`0 < x ≤ 1`, `1 ≤ y` and `y² ≤ n`. -/
theorem reciprocal_quadrature {x y : ℝ} (hx : 0 < x) (hx' : x ≤ 1) (hy : 1 ≤ y)
    (n : ℕ) (hn : y ^ 2 ≤ n) :
    |Real.log n - (∑ j ∈ Finset.range (n + 1), (x + j) / ((x + j) ^ 2 + y ^ 2)) -
      Real.log y| ≤ 10 / y := by
  have hy' : 0 < y := zero_lt_one.trans_le hy
  have hyn : y ≤ (n : ℝ) := by nlinarith [mul_nonneg hy'.le (sub_nonneg.mpr hy)]
  have hn' : 0 < (n : ℝ) := hy'.trans_le hyn
  let F (j : ℕ) := logRadius y (x + j)
  let f (j : ℕ) := reciprocalReal y (x + j)
  let Q (j : ℕ) := 4 / (x + j + y)
  have hstep (j : ℕ) : |f j - (F (j + 1) - F j)| ≤ Q j - Q (j + 1) := by
    simpa [F, f, Q, Nat.cast_add, add_assoc, add_left_comm, add_comm] using
      (logRadius_step hy (show 0 < x + (j : ℝ) by positivity))
  have hsum : |(∑ j ∈ range (n + 1), f j) - (F (n + 1) - F 0)| ≤ 4 / y := by
    calc
      _ = |∑ j ∈ range (n + 1), (f j - (F (j + 1) - F j))| := by
        rw [sum_sub_distrib, sum_range_sub]
      _ ≤ ∑ j ∈ range (n + 1), |f j - (F (j + 1) - F j)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range (n + 1), (Q j - Q (j + 1)) := sum_le_sum (fun j _ ↦ hstep j)
      _ = Q 0 - Q (n + 1) := sum_range_sub' Q (n + 1)
      _ ≤ 4 / y := by
        refine (sub_le_self _ (by dsimp [Q]; positivity)).trans ?_
        dsimp [Q]
        rw [Nat.cast_zero, add_zero]
        exact div_le_div_of_nonneg_left (by norm_num) hy' (by linarith)
  have hlow : 0 ≤ F 0 - Real.log y ∧ F 0 - Real.log y ≤ 1 / y := by
    have hx2 : x ^ 2 ≤ 1 := by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx')]
    simpa [F] using logRadius_sub_log_bounds (t := x) hy' (by positivity : 0 < y + 1)
      (by linarith [sq_nonneg x]) (by nlinarith : x ^ 2 + y ^ 2 ≤ (y + 1) ^ 2)
  have hhigh : 0 ≤ F (n + 1) - Real.log n ∧ F (n + 1) - Real.log n ≤ 3 / n := by
    have hleft : (n : ℝ) ≤ x + n + 1 := by linarith
    have hright : x + n + 1 ≤ (n : ℝ) + 2 := by linarith
    have hleft2 := pow_le_pow_left₀ hn'.le hleft 2
    have hright2 := pow_le_pow_left₀ (hn'.le.trans hleft) hright 2
    simpa [F, Nat.cast_add, ← add_assoc] using
      logRadius_sub_log_bounds (y := y) (t := x + n + 1) hn'
        (by positivity : 0 < (n : ℝ) + 3)
        (by linarith [sq_nonneg y]) (by nlinarith : (x + n + 1) ^ 2 + y ^ 2 ≤ ((n : ℝ) + 3) ^ 2)
  have hhigh' : F (n + 1) - Real.log n ≤ 3 / y :=
    hhigh.2.trans (div_le_div_of_nonneg_left (by norm_num) hy' hyn)
  have hinv : 0 ≤ 1 / y := by positivity
  change |Real.log n - (∑ j ∈ range (n + 1), f j) - Real.log y| ≤ 10 / y
  rw [abs_le] at hsum ⊢
  simp only [div_eq_mul_inv, one_mul] at hsum hlow hhigh' hinv ⊢
  constructor <;> linarith [hsum.1, hsum.2, hlow.1, hlow.2, hhigh.1]

end ZetaPrimeTrap

/-- info: 'ZetaPrimeTrap.reciprocal_quadrature' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZetaPrimeTrap.reciprocal_quadrature
