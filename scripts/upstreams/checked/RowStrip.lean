module

public import MovingBound
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public section

namespace LegendreConjecture.Checked

open Filter Real

/-- For some positive exponent gain, every strip up to that width eventually has at most three
failed rows. -/
theorem wider_strip :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in Filter.atTop, ∀ T : ℕ,
      (T : ℝ) ≤ (n : ℝ) ^ (1 / 2 + ε) → (RowGeometry.failedRows n T).card ≤ 3 := by
  obtain ⟨D, hD⟩ := three_failed_rows
  let ε : ℝ := 1 / (4 * ((D : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hscale : 4 * ((D : ℝ) + 1) * ε = 1 :=
    mul_div_cancel₀ 1 (by positivity)
  have hwidth_gap : 0 < 1 / 2 - ε := by
    nlinarith only [hscale, mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hε.le]
  have hpower_gap : 0 < 1 - 2 * ε * (D : ℝ) := by
    nlinarith only [hscale, hε]
  have hwidth : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 2 - ε)) atTop atTop :=
    (tendsto_rpow_atTop hwidth_gap).comp tendsto_natCast_atTop_atTop
  have hpower : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - 2 * ε * (D : ℝ))) atTop atTop :=
    (tendsto_rpow_atTop hpower_gap).comp tendsto_natCast_atTop_atTop
  refine ⟨ε, hε, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hwidth.eventually_gt_atTop 2,
    hpower.eventually_gt_atTop ((6 : ℝ) ^ D)] with n hn hwidth_large hpower_large
  intro T hT
  have hn_one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : 0 < (n : ℝ) := zero_lt_one.trans_le hn_one
  have hhalf : (T : ℝ) ≤ (n : ℝ) / 2 := by
    rw [show 1 / 2 - ε = 1 - (1 / 2 + ε) by ring, rpow_sub hn_pos, rpow_one] at hwidth_large
    have h := (lt_div_iff₀ (rpow_pos_of_pos hn_pos _)).mp hwidth_large
    linarith only [h, hT]
  have hTn : T < n := by
    exact_mod_cast (show (T : ℝ) < n by linarith only [hhalf, hn_pos])
  have hden : (n : ℝ) / 2 ≤ ((n - T : ℕ) : ℝ) := by
    rw [Nat.cast_sub hTn.le]
    linarith only [hhalf]
  have hquot : ((T ^ 2 / (n - T) : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (2 * ε) := calc
    _ ≤ (T : ℝ) ^ (2 : ℕ) / ((n - T : ℕ) : ℝ) := by
      rw [← Nat.cast_pow]
      exact Nat.cast_div_le
    _ ≤ (T : ℝ) ^ (2 : ℕ) / ((n : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    _ ≤ ((n : ℝ) ^ (1 / 2 + ε)) ^ (2 : ℕ) / ((n : ℝ) / 2) :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hT 2) (by positivity)
    _ = _ := by
      rw [← rpow_natCast _ 2, ← rpow_mul hn_pos.le]
      have he : (1 / 2 + ε) * ((2 : ℕ) : ℝ) = 2 * ε + 1 := by push_cast; ring
      rw [he, rpow_add_one hn_pos.ne']
      field_simp [hn_pos.ne']
  have hbase : ((T ^ 2 / (n - T) : ℕ) : ℝ) + 4 ≤ 6 * (n : ℝ) ^ (2 * ε) := by
    linarith only [hquot, one_le_rpow hn_one (by positivity : 0 ≤ 2 * ε)]
  apply hD n T hTn
  suffices (((T ^ 2 / (n - T) : ℕ) : ℝ) + 4) ^ D < (n : ℝ) by exact_mod_cast this
  calc
    _ ≤ (6 * (n : ℝ) ^ (2 * ε)) ^ D := pow_le_pow_left₀ (by positivity) hbase D
    _ = (6 : ℝ) ^ D * (n : ℝ) ^ (2 * ε * (D : ℝ)) := by
      rw [mul_pow, rpow_mul hn_pos.le (2 * ε) (D : ℝ), rpow_natCast]
    _ < (n : ℝ) := by
      rw [rpow_sub hn_pos, rpow_one] at hpower_large
      exact (lt_div_iff₀ (rpow_pos_of_pos hn_pos _)).mp hpower_large

end LegendreConjecture.Checked

/-- info: 'LegendreConjecture.Checked.wider_strip' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.wider_strip
