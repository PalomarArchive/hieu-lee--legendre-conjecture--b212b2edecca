module

public import LegendreConjecture.OneSidedZeros
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative comparison of logarithmic and linear offsets from a square interval's center. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Real

@[expose] noncomputable def linearOffset (n m : ℕ) : ℝ := ((m : ℝ) - squareCenter n) / n

theorem linear_offset_control {n m : ℕ} {H : ℝ} (hm : 1 ≤ m) (hH : 2 ≤ H)
    (hn : 100 * H ≤ (n : ℝ)) :
    (|logOffset n m| ≤ H / 8 → |linearOffset n m| ≤ H) ∧
      (|linearOffset n m| ≤ H → |logOffset n m| ≤ 8 * H ∧
        |logOffset n m - linearOffset n m| ≤ 100 * H ^ 2 / n) := by
  let x := squareCenter n
  let z := log (m : ℝ) - log x
  have hnlarge : (200 : ℝ) ≤ n := by linarith
  have hnpos : 0 < (n : ℝ) := by linarith
  have hmpos : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hx_lower : (n : ℝ) ^ 2 ≤ x := by
    dsimp [x, squareCenter]
    linarith
  have hxpos : 0 < x := (pow_pos hnpos 2).trans_le hx_lower
  have hx_upper : x ≤ 2 * (n : ℝ) ^ 2 := by
    dsimp [x, squareCenter]
    have h := mul_nonneg (show 0 ≤ (n : ℝ) - 2 by linarith) hnpos.le
    nlinarith only [h, hnlarge]
  have hx_scale : x / n ≤ 2 * n := (div_le_iff₀ hnpos).2 (by nlinarith only [hx_upper])
  have hx_scale_nonneg : 0 ≤ x / n := div_nonneg hxpos.le hnpos.le
  have hheight_lower : (n : ℝ) ≤ height n := by unfold height; linarith
  have hheight_upper : height n ≤ 2 * n := by unfold height; linarith
  have hlog : logOffset n m = height n * z := rfl
  have hexp : exp z = (m : ℝ) / x := by
    change exp (log (m : ℝ) - log x) = _
    rw [exp_sub, exp_log hmpos, exp_log hxpos]
  have hlin : linearOffset n m = (x / n) * (exp z - 1) := by
    change ((m : ℝ) - x) / n = _
    rw [hexp, div_sub_one hxpos.ne']
    field_simp [hnpos.ne', hxpos.ne']
  have hlog_abs : |logOffset n m| = height n * |z| := by
    rw [hlog, abs_mul, abs_of_nonneg (hnpos.le.trans hheight_lower)]
  constructor
  · intro hs
    rw [hlog_abs] at hs
    have hzn : (n : ℝ) * |z| ≤ H / 8 :=
      (mul_le_mul_of_nonneg_right hheight_lower (abs_nonneg _)).trans hs
    have hzsmall : |z| ≤ 1 := calc
      |z| ≤ H / 8 / n := (le_div_iff₀ hnpos).2 (by rwa [mul_comm])
      _ ≤ 1 := (div_le_iff₀ hnpos).2 (by linarith)
    rw [hlin, abs_mul, abs_of_nonneg hx_scale_nonneg]
    calc
      _ ≤ (2 * n) * (2 * |z|) :=
        mul_le_mul hx_scale (abs_exp_sub_one_le hzsmall) (abs_nonneg _) (by positivity)
      _ ≤ H := by nlinarith only [hzn, hH]
  · intro hs
    change |((m : ℝ) - x) / n| ≤ H at hs
    rw [abs_div, abs_of_pos hnpos] at hs
    obtain ⟨hdelta_lower, hdelta_upper⟩ := abs_le.mp ((div_le_iff₀ hnpos).1 hs)
    have hm_lower : (n : ℝ) ^ 2 / 2 ≤ m := by
      have h := mul_le_mul_of_nonneg_right (show H ≤ (n : ℝ) / 2 by linarith) hnpos.le
      nlinarith only [h, hdelta_lower, hx_lower]
    have hx_lower' : (n : ℝ) ^ 2 / 2 ≤ x := by linarith only [hx_lower, sq_nonneg (n : ℝ)]
    have hratio : H * n = (2 * H / n) * ((n : ℝ) ^ 2 / 2) := by
      field_simp [hnpos.ne']
    have hratio_nonneg : 0 ≤ 2 * H / n := by positivity
    have hz_upper : z ≤ 2 * H / n := by
      calc
        z = log ((m : ℝ) / x) := (log_div hmpos.ne' hxpos.ne').symm
        _ ≤ ((m : ℝ) - x) / x := by
          simpa only [div_sub_one hxpos.ne'] using log_le_sub_one_of_pos (div_pos hmpos hxpos)
        _ ≤ _ := (div_le_iff₀ hxpos).2 <| hdelta_upper.trans <| hratio.le.trans <|
          mul_le_mul_of_nonneg_left hx_lower' hratio_nonneg
    have hz_neg_upper : -z ≤ 2 * H / n := by
      calc
        -z = log (x / m) := by rw [log_div hxpos.ne' hmpos.ne']; exact neg_sub _ _
        _ ≤ (x - (m : ℝ)) / m := by
          simpa only [div_sub_one hmpos.ne'] using log_le_sub_one_of_pos (div_pos hxpos hmpos)
        _ ≤ _ := by
          apply (div_le_iff₀ hmpos).2
          calc
            x - (m : ℝ) ≤ H * n := by linarith only [hdelta_lower]
            _ = (2 * H / n) * ((n : ℝ) ^ 2 / 2) := hratio
            _ ≤ _ := mul_le_mul_of_nonneg_left hm_lower hratio_nonneg
    have hz : |z| ≤ 2 * H / n := abs_le.mpr ⟨by linarith only [hz_neg_upper], hz_upper⟩
    have hzsmall : |z| ≤ 1 := hz.trans ((div_le_iff₀ hnpos).2 (by linarith))
    constructor
    · rw [hlog_abs]
      calc
        _ ≤ (2 * n) * (2 * H / n) :=
          mul_le_mul hheight_upper hz (abs_nonneg _) (by positivity)
        _ = 4 * H := by field_simp [hnpos.ne']; ring
        _ ≤ 8 * H := by linarith
    · have hheight_gap : |height n - x / n| ≤ 1 := by
        rw [show height n - x / n = 1 - (1 / 2 : ℝ) / n by
          dsimp [height, x, squareCenter]
          field_simp [hnpos.ne']
          ring]
        have hhalf_le : (1 / 2 : ℝ) / n ≤ 1 := (div_le_iff₀ hnpos).2 (by linarith)
        have hhalf_nonneg : 0 ≤ (1 / 2 : ℝ) / n := by positivity
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hz_sq : z ^ 2 ≤ (2 * H / n) ^ 2 := by
        rw [← sq_abs z]
        exact pow_le_pow_left₀ (abs_nonneg _) hz 2
      rw [hlog, hlin, show height n * z - (x / n) * (exp z - 1) =
        (height n - x / n) * z - (x / n) * (exp z - 1 - z) by ring]
      calc
        _ ≤ |(height n - x / n) * z| + |(x / n) * (exp z - 1 - z)| := by
          simpa only [sub_zero, zero_sub, abs_neg] using
            abs_sub_le ((height n - x / n) * z) 0 ((x / n) * (exp z - 1 - z))
        _ = |height n - x / n| * |z| + (x / n) * |exp z - 1 - z| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hx_scale_nonneg]
        _ ≤ 2 * H / n + (2 * n) * (2 * H / n) ^ 2 := by
          apply add_le_add
          · simpa only [one_mul] using mul_le_mul hheight_gap hz (abs_nonneg _) zero_le_one
          · exact mul_le_mul hx_scale ((abs_exp_sub_one_sub_id_le hzsmall).trans hz_sq)
              (abs_nonneg _) (by positivity)
        _ = (2 * H + 8 * H ^ 2) / n := by field_simp [hnpos.ne']; ring
        _ ≤ 100 * H ^ 2 / n := by
          apply div_le_div_of_nonneg_right _ hnpos.le
          nlinarith only [mul_nonneg (show 0 ≤ H by linarith) (show 0 ≤ H - 2 by linarith)]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.linear_offset_control' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.linear_offset_control
