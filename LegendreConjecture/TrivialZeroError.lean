module

public import LegendreConjecture.OneSidedZeros
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform bound for the trivial-zero contribution to the explicit formula. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Real

@[expose] noncomputable def trivialContribution (η : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ v in (-1 : ℝ)..1, η v * kernel (height n * v) t *
    (exp (-(log (squareCenter n) + v) / 2) / (exp (2 * (log (squareCenter n) + v)) - 1))

theorem trivialContribution_bound {η : ℝ → ℝ} (hη : ∀ x, |η x| ≤ 1)
    {n : ℕ} (hn : 4 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    |trivialContribution η n t| ≤ 2 * t / (n : ℝ) ^ 2 := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnSq : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos (by linarith)
  have hcenter : 0 < squareCenter n := by unfold squareCenter; positivity
  have hbase : (n : ℝ) + 1 ≤ squareCenter n / 3 := by
    have hfour := mul_le_mul_of_nonneg_left hnR hn0
    unfold squareCenter
    nlinarith only [hfour, hnR]
  have hkernel (u : ℝ) : |kernel u t| ≤ t := by
    have hdiv : 0 ≤ t / π := div_nonneg ht pi_pos.le
    rw [kernel, abs_mul, abs_of_nonneg hdiv]
    calc
      _ ≤ (t / π) * 1 := mul_le_mul_of_nonneg_left (abs_sinc_le_one _) hdiv
      _ = t / π := mul_one _
      _ ≤ t := div_le_self ht (by linarith [pi_gt_three])
  rw [trivialContribution, ← Real.norm_eq_abs]
  calc
    _ ≤ (t / (n : ℝ) ^ 2) * |(1 : ℝ) - (-1)| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro v hv
      rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hv
      let u := log (squareCenter n) + v
      have hexp : (n : ℝ) + 1 ≤ exp u := by
        calc
          _ ≤ squareCenter n / 3 := hbase
          _ ≤ squareCenter n / exp 1 :=
            div_le_div_of_nonneg_left hcenter.le (exp_pos 1) exp_one_lt_three.le
          _ = exp (log (squareCenter n) + (-1)) := by
            rw [exp_add, exp_log hcenter, exp_neg, div_eq_mul_inv]
          _ ≤ exp u := exp_le_exp.mpr (add_le_add le_rfl hv.1.le)
      have hu : 0 ≤ u := one_le_exp_iff.mp (by linarith only [hexp, hnR])
      have hden : (n : ℝ) ^ 2 ≤ exp (2 * u) - 1 := by
        have hsquare := pow_le_pow_left₀ (show 0 ≤ (n : ℝ) + 1 by positivity) hexp 2
        rw [two_mul, exp_add, ← pow_two]
        nlinarith only [hsquare, hnR]
      have hfactor : |exp (-u / 2) / (exp (2 * u) - 1)| ≤ 1 / (n : ℝ) ^ 2 := by
        have hdenPos := hnSq.trans_le hden
        rw [abs_of_nonneg (div_nonneg (exp_pos _).le hdenPos.le)]
        calc
          _ ≤ 1 / (exp (2 * u) - 1) :=
            div_le_div_of_nonneg_right (exp_le_one_iff.mpr (by linarith)) hdenPos.le
          _ ≤ _ := one_div_le_one_div_of_le hnSq hden
      have hweighted : |η v| * |kernel (height n * v) t| ≤ t := by
        simpa only [one_mul] using
          mul_le_mul (hη v) (hkernel (height n * v)) (abs_nonneg _) zero_le_one
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc
        _ ≤ t * (1 / (n : ℝ) ^ 2) := mul_le_mul hweighted hfactor (abs_nonneg _) ht
        _ = _ := mul_one_div _ _
    _ = _ := by
      rw [show |(1 : ℝ) - (-1)| = 2 by norm_num, mul_comm, ← mul_div_assoc]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.trivialContribution_bound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.trivialContribution_bound
