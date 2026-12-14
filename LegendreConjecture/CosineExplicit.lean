module

public import LegendreConjecture.PrimeCountFromSamples
public import LegendreConjecture.GuinandWeil
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The compact log-axis cosine tests and their exact prime-side samples. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.ExactCosineCriterion

open OneSidedZeros PrimePowerFilter Real Set
open scoped ArithmeticFunction ContDiff Topology

/-- The log-axis test with the parameter used for the odd family of samples. -/
def cosineAxisTest (n : ℕ) (b y : ℝ) : ℝ :=
  let v := y - log (squareCenter n)
  let u := v / windowRadius n
  Q |u| * (∏ j ∈ properPrimePowers n, sinc (π * (v / logRatio n j)) ^ 2) *
    (b * sinc (b * u))

theorem cosineAxisTest_one (n : ℕ) (v : ℝ) :
    cosineAxisTest n 1 (log (squareCenter n) + v) = P n v := by
  simp only [cosineAxisTest, add_sub_cancel_left, P, one_mul]
  rw [mul_right_comm]

private theorem center_pos (n : ℕ) : 0 < squareCenter n := by
  unfold squareCenter
  positivity

private theorem Q_eq_zero_of_one_le {z : ℝ} (hz : 1 ≤ z) : Q z = 0 := by
  rcases hz.eq_or_lt with rfl | h
  · norm_num [Q]
  · rw [Q, ite_eq_right (show ¬ z < 0 by linarith),
      ite_eq_right (show ¬ z ≤ 1 / 2 by linarith), ite_eq_right h.not_ge]

theorem cosineAxisTest_support (n : ℕ) (b : ℝ) :
    Function.support (cosineAxisTest n b) ⊆
      Ioo (log (squareCenter n) - windowRadius n) (log (squareCenter n) + windowRadius n) := by
  intro y hy
  have hy' : Q |(y - log (squareCenter n)) / windowRadius n| ≠ 0 := by
    intro h
    exact hy (by simp [cosineAxisTest, h])
  have h := lt_of_not_ge (fun hz ↦ hy' (Q_eq_zero_of_one_le hz))
  rw [abs_div, abs_of_pos (windowRadius_pos n), div_lt_iff₀ (windowRadius_pos n), one_mul,
    abs_lt] at h
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

theorem cosineAxisTest_compact (n : ℕ) (b : ℝ) : HasCompactSupport (cosineAxisTest n b) :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    ((cosineAxisTest_support n b).trans Ioo_subset_Icc_self)

private theorem lower_edge (n : ℕ) :
    log (squareCenter n) - windowRadius n = log (squareCenter n ^ 2 / ((n : ℝ) + 1) ^ 2) := by
  have hp : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
  rw [windowRadius, log_div hp.ne' (center_pos n).ne', log_div (pow_ne_zero _ (center_pos n).ne')
    hp.ne']
  simp only [log_pow]
  ring

private theorem upper_edge (n : ℕ) :
    log (squareCenter n) + windowRadius n = log (((n : ℝ) + 1) ^ 2) := by
  have hp : 0 < ((n : ℝ) + 1) ^ 2 := by positivity
  rw [windowRadius, log_div hp.ne' (center_pos n).ne']
  ring

private theorem lower_edge_gt_square {n : ℕ} (hn : 0 < n) :
    log ((n : ℝ) ^ 2) < log (squareCenter n) - windowRadius n := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [lower_edge]
  refine log_lt_log (by positivity) ((lt_div_iff₀ (by positivity)).mpr ?_)
  calc
    (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 2 = ((n : ℝ) * ((n : ℝ) + 1)) ^ 2 := by ring
    _ < squareCenter n ^ 2 := by
      apply pow_lt_pow_left₀ _ (by positivity) (by decide : 2 ≠ 0)
      unfold squareCenter
      linarith only

theorem cosineAxisTest_lower_edge_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < log (squareCenter n) - windowRadius n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : 1 < (n : ℝ) ^ 2 := by nlinarith only [hnR, sq_nonneg ((n : ℝ) - 2)]
  exact (log_pos hpow).trans (lower_edge_gt_square (by omega))

theorem cosineAxisTest_positive_axis {n : ℕ} (hn : 2 ≤ n) (b : ℝ) :
    ∀ y ≤ 0, cosineAxisTest n b y = 0 := by
  intro y hy
  by_contra h
  exact (not_lt_of_ge (hy.trans (cosineAxisTest_lower_edge_pos hn).le))
    (cosineAxisTest_support n b h).1

private theorem log_mem_window_of_test_ne {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m) {b : ℝ}
    (h : cosineAxisTest n b (log m) ≠ 0) :
    m ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨hlo, hhi⟩ := cosineAxisTest_support n b h
  change log (squareCenter n) - windowRadius n < log (m : ℝ) at hlo
  change log (m : ℝ) < log (squareCenter n) + windowRadius n at hhi
  rw [upper_edge] at hhi
  have hlo' := (log_lt_log_iff (by positivity : (0 : ℝ) < (n : ℝ) ^ 2) hmR).mp
    ((lower_edge_gt_square (by omega : 0 < n)).trans hlo)
  have hhi' := (log_lt_log_iff hmR (by positivity)).mp hhi
  exact Finset.mem_Ioo.mpr ⟨by exact_mod_cast hlo', by exact_mod_cast hhi'⟩

private theorem continuous_Q_abs : Continuous (fun z : ℝ ↦ Q |z|) := by
  let g (z : ℝ) := (1 - |z|) ^ 2 / (2 * max |z| (1 / 2))
  have hg : Continuous g := by
    unfold g
    apply Continuous.div (by fun_prop) (by fun_prop)
    intro z
    have h := le_max_right |z| (1 / 2 : ℝ)
    linarith
  have h : Continuous (fun z : ℝ ↦ if |z| ≤ 1 / 2 then 1 - 3 * |z| / 2
      else if |z| ≤ 1 then g z else 0) := by
    refine Continuous.if_le (by fun_prop) ?_ continuous_abs continuous_const ?_
    · refine Continuous.if_le hg continuous_const continuous_abs continuous_const ?_
      intro z hz
      dsimp [g]
      rw [hz]
      norm_num
    · intro z hz
      have hz' : |z| ≤ 1 := by linarith only [hz]
      rw [ite_eq_left hz']
      dsimp [g]
      rw [hz]
      norm_num
  refine h.congr ?_
  intro z
  rw [Q, ite_eq_right (not_lt.mpr (abs_nonneg z))]
  by_cases hz : |z| ≤ 1 / 2
  · simp only [ite_eq_left hz]
  · simp only [ite_eq_right hz, g, max_eq_left (le_of_lt (lt_of_not_ge hz))]

theorem cosineAxisTest_continuous (n : ℕ) (b : ℝ) : Continuous (cosineAxisTest n b) := by
  unfold cosineAxisTest
  dsimp only
  exact ((continuous_Q_abs.comp (by fun_prop)).mul
    (continuous_finsetProd _ fun _ _ ↦ (continuous_sinc.comp (by fun_prop)).pow _)).mul
    (continuous_const.mul (continuous_sinc.comp (by fun_prop)))

theorem cosineAxisTest_neg (n : ℕ) (b y : ℝ) :
    cosineAxisTest n (-b) y = -cosineAxisTest n b y := by
  simp only [cosineAxisTest, neg_mul, sinc_neg, mul_neg]

private theorem log_sample {n m : ℕ} (hm : 0 < m) :
    log (m : ℝ) - log (squareCenter n) = logRatio n m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rw [logRatio, log_div hmR.ne' (center_pos n).ne']

private theorem interior_sum_eq_samples (n : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2), f m = ∑ i : Fin (2 * n), f (cosineMomentIndex n i) := by
  symm
  refine Finset.sum_bij (fun i _ ↦ cosineMomentIndex n i) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i _
    rw [Finset.mem_Ioo, cosineMomentIndex, show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring]
    have := i.isLt
    omega
  · intro i _ j _ h
    exact Fin.ext (Nat.add_left_cancel h)
  · intro m hm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioo.mp hm
    rw [show (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 by ring] at hhi
    let i : Fin (2 * n) := ⟨m - (n ^ 2 + 1), by omega⟩
    refine ⟨i, Finset.mem_univ _, ?_⟩
    unfold cosineMomentIndex
    dsimp only [i]
    omega

private theorem cosineAxisTest_prime_tsum {n : ℕ} (hn : 2 ≤ n) (b : ℝ) :
    ∑' m : ℕ, Λ m / sqrt m * cosineAxisTest n b (log m) =
      ∑ m ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2), Λ m / sqrt m * cosineAxisTest n b (log m) := by
  refine tsum_eq_sum fun m hm ↦ ?_
  by_cases hm0 : m = 0
  · simp [hm0]
  have hzero : cosineAxisTest n b (log m) = 0 := by
    by_contra h
    exact hm (log_mem_window_of_test_ne hn (Nat.pos_of_ne_zero hm0) h)
  rw [hzero, mul_zero]

theorem cosineAxisTest_prime_samples {n : ℕ} (hn : 2 ≤ n) (b : ℝ) :
    ∑' m : ℕ, Λ m / sqrt m * cosineAxisTest n b (log m) =
      ∑ i, cosineSampleWeight n i * (b * sinc (b * cosineSampleOffset n i)) := by
  rw [cosineAxisTest_prime_tsum hn, interior_sum_eq_samples]
  apply Finset.sum_congr rfl
  intro i _
  have hm : 0 < cosineMomentIndex n i := by unfold cosineMomentIndex; omega
  unfold cosineAxisTest cosineSampleWeight cosineSampleOffset notch
  rw [log_sample hm]
  ring

theorem cosineAxisTest_prime_one {n : ℕ} (hn : 2 ≤ n) :
    ∑' m : ℕ, Λ m / sqrt m * cosineAxisTest n 1 (log m) =
      ∑ m ∈ Finset.Ioo (n ^ 2) ((n + 1) ^ 2), arithmeticWeight n m * Λ m * notch n m := by
  rw [cosineAxisTest_prime_tsum hn]
  apply Finset.sum_congr rfl
  intro m hm
  have hm0 := (Nat.zero_le _).trans_lt (Finset.mem_Ioo.mp hm).1
  unfold cosineAxisTest arithmeticWeight notch
  rw [log_sample hm0]
  simp only [one_mul]
  ring

end LegendreConjecture.ExactCosineCriterion

/-- info: 'LegendreConjecture.ExactCosineCriterion.cosineAxisTest_prime_samples' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.cosineAxisTest_prime_samples
