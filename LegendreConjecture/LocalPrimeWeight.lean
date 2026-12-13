module

public import LegendreConjecture.ExplicitFormulaError
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The local prime weights have a common leading term near the square center. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Real Filter

private theorem bump_sub_one_bound {η : ℝ → ℝ} (hη : SmoothBump η) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ v : ℝ, |v| ≤ 1 → |η v - 1| ≤ L * |v| := by
  have hzero : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num [Set.mem_Icc]
  have hcont : Continuous (deriv η) := hη.smooth.continuous_deriv (by simp)
  obtain ⟨z, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, hzero⟩ hcont.norm.continuousOn
  refine ⟨‖deriv η z‖, norm_nonneg _, fun v hv ↦ ?_⟩
  have hv' : v ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hv
  have hd := hη.smooth.differentiable (by simp)
  simpa only [hη.center, sub_zero, Real.norm_eq_abs] using
    (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun x _ ↦ hd x) (fun x hx ↦ isMaxOn_iff.mp hmax x hx) hzero hv'

/-- Uniform approximation of a prime weight in a window about the square center. -/
theorem local_prime_weight {η : ℝ → ℝ} (hη : SmoothBump η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ) (H : ℝ),
      p.Prime → 2 ≤ H → 100 * H ≤ n → |(p : ℝ) - squareCenter n| ≤ H * n →
      |logOffset n p| ≤ 8 * H → |primeWeight η n p - 2 * log n / n| ≤ C * H * log n / n^2 := by
  obtain ⟨L, hL, hbump⟩ := bump_sub_one_bound hη
  refine ⟨26 + 32 * L, by linarith, Eventually.of_forall ?_⟩
  intro n p H hp hH hwidth hwindow hoffset
  have hnlarge : (200 : ℝ) ≤ n := by linarith only [hH, hwidth]
  have hn : 0 < (n : ℝ) := by linarith only [hnlarge]
  have hH0 : 0 ≤ H := by linarith only [hH]
  have hp0 : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
  have hlogn : 1 ≤ log (n : ℝ) := (le_log_iff_exp_le hn).mpr
    (by linarith only [exp_one_lt_three, hnlarge])
  let v := log (p : ℝ) - log (squareCenter n)
  have hv : |v| ≤ 8 * H / n := by
    change |height n * v| ≤ 8 * H at hoffset
    have ht : 0 ≤ height n := by unfold height; positivity
    rw [abs_mul, abs_of_nonneg ht] at hoffset
    apply (le_div_iff₀ hn).2
    calc
      |v| * n ≤ height n * |v| := by
        rw [mul_comm |v|]
        exact mul_le_mul_of_nonneg_right (by unfold height; linarith) (abs_nonneg _)
      _ ≤ 8 * H := hoffset
  have hηv : |η v - 1| ≤ L * (8 * H / n) := by
    have hv1 : |v| ≤ 1 := hv.trans ((div_le_iff₀ hn).2 (by linarith only [hwidth, hH]))
    exact (hbump v hv1).trans (mul_le_mul_of_nonneg_left hv hL)
  have hcenter : 0 ≤ squareCenter n - (n : ℝ)^2 := by
    unfold squareCenter
    linarith only [hn]
  have hcenter' : squareCenter n - (n : ℝ)^2 ≤ 2 * n := by
    unfold squareCenter
    linarith only [hnlarge]
  have hlogcenter : |log (squareCenter n) - 2 * log n| ≤ 2 / n := by
    have hn2 : 0 < (n : ℝ)^2 := sq_pos_of_pos hn
    have hc : 0 < squareCenter n := by linarith only [hn2, hcenter]
    have hlog := log_le_sub_one_of_pos (div_pos hc hn2)
    rw [log_div hc.ne' hn2.ne'] at hlog
    have hlogs : log ((n : ℝ)^2) ≤ log (squareCenter n) :=
      log_le_log hn2 (sub_nonneg.mp hcenter)
    rw [← show log ((n : ℝ)^2) = 2 * log n by simp [log_pow],
      abs_of_nonneg (sub_nonneg.mpr hlogs)]
    calc
      _ ≤ squareCenter n / (n : ℝ)^2 - 1 := hlog
      _ = (squareCenter n - (n : ℝ)^2) / (n : ℝ)^2 := by rw [sub_div, div_self hn2.ne']
      _ ≤ (2 * n) / (n : ℝ)^2 := div_le_div_of_nonneg_right hcenter' hn2.le
      _ = 2 / n := by field_simp
  have hlogp : |log (p : ℝ) - 2 * log n| ≤ 9 * H / n := by
    calc
      _ = |v + (log (squareCenter n) - 2 * log n)| := by dsimp [v]; ring_nf
      _ ≤ |v| + |log (squareCenter n) - 2 * log n| := abs_add_le _ _
      _ ≤ 8 * H / n + 2 / n := add_le_add hv hlogcenter
      _ ≤ 9 * H / n := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by linarith only [hH]) hn.le
  have hdist : |(p : ℝ) - (n : ℝ)^2| ≤ (H + 2) * n := by
    calc
      _ = |((p : ℝ) - squareCenter n) + (squareCenter n - (n : ℝ)^2)| := by ring_nf
      _ ≤ |(p : ℝ) - squareCenter n| + |squareCenter n - (n : ℝ)^2| := abs_add_le _ _
      _ ≤ H * n + 2 * n := by rw [abs_of_nonneg hcenter]; exact add_le_add hwindow hcenter'
      _ = _ := by ring
  let s := sqrt (p : ℝ)
  have hs0 : 0 ≤ s := sqrt_nonneg _
  have hsq : s^2 = (p : ℝ) := sq_sqrt hp0
  have hs : (n : ℝ) / 2 ≤ s := by
    apply (le_sqrt (by positivity) hp0).2
    have hprod := mul_le_mul_of_nonneg_right
      (show H + 2 ≤ (n : ℝ) / 2 by linarith only [hH, hwidth, hnlarge]) hn.le
    nlinarith only [(abs_le.mp hdist).1, hprod, sq_nonneg (n : ℝ)]
  have hspos : 0 < s := by linarith only [hs, hn]
  have hsclose : |s - n| ≤ H + 2 := by
    apply le_of_mul_le_mul_right _ hn
    calc
      |s - n| * n ≤ |s - n| * (s + n) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hs0) (abs_nonneg _)
      _ = |(p : ℝ) - (n : ℝ)^2| := by
        rw [← abs_of_nonneg (add_nonneg hs0 hn.le), ← abs_mul, ← hsq]
        ring_nf
      _ ≤ (H + 2) * n := hdist
  have hsplit : primeWeight η n p - 2 * log n / n =
      ((log (p : ℝ) - 2 * log n) * η v +
        (2 * log n * (η v - 1) + 2 * log n * (n - s) / n)) / s := by
    rw [primeWeight, ArithmeticFunction.vonMangoldt_apply_prime hp]
    change log (p : ℝ) * η v / s - 2 * log n / n = _
    field_simp [hn.ne', hspos.ne']
    ring
  have hlogTerm : |(log (p : ℝ) - 2 * log n) * η v| ≤ 9 * H * log n / n := by
    rw [abs_mul, abs_of_nonneg (hη.nonneg v)]
    calc
      _ ≤ |log (p : ℝ) - 2 * log n| :=
        mul_le_of_le_one_right (abs_nonneg _) (hη.le_one v)
      _ ≤ 9 * H / n := hlogp
      _ ≤ 9 * H * log n / n := by
        apply div_le_div_of_nonneg_right _ hn.le
        exact le_mul_of_one_le_right (by positivity) hlogn
  have hlog2 : 0 ≤ 2 * log (n : ℝ) := by linarith only [hlogn]
  have hηTerm : |2 * log n * (η v - 1)| ≤ 16 * L * H * log n / n := by
    rw [abs_mul, abs_of_nonneg hlog2]
    calc
      _ ≤ 2 * log n * (L * (8 * H / n)) := mul_le_mul_of_nonneg_left hηv hlog2
      _ = _ := by ring
  have hsTerm : |2 * log n * (n - s) / n| ≤ 4 * H * log n / n := by
    rw [abs_div, abs_of_pos hn, abs_mul, abs_of_nonneg hlog2, abs_sub_comm]
    apply div_le_div_of_nonneg_right _ hn.le
    calc
      _ ≤ 2 * log n * (H + 2) := mul_le_mul_of_nonneg_left hsclose hlog2
      _ ≤ 2 * log n * (2 * H) := mul_le_mul_of_nonneg_left (by linarith only [hH]) hlog2
      _ = _ := by ring
  rw [hsplit, abs_div, abs_of_pos hspos]
  calc
    _ ≤ (9 * H * log n / n + (16 * L * H * log n / n + 4 * H * log n / n)) / s :=
      div_le_div_of_nonneg_right ((abs_add_le _ _).trans
        (add_le_add hlogTerm ((abs_add_le _ _).trans (add_le_add hηTerm hsTerm)))) hs0
    _ = ((13 + 16 * L) * H * log n / n) / s := by ring
    _ ≤ ((13 + 16 * L) * H * log n / n) / ((n : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hs
    _ = _ := by
      field_simp [hn.ne']
      ring

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.local_prime_weight' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.local_prime_weight
