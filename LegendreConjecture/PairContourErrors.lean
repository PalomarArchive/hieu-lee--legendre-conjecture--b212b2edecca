module

public import LegendreConjecture.PairHeights

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The separate contour errors of Gou–Wang–Xu at the selected square scales. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Real

/-- The error in (5.10) before splitting the mixed moment at `2M`. -/
@[expose] noncomputable def pairContourMomentError (B H : ℝ) : ℝ :=
  pairWidth H ^ 2 * log H ^ B

/-- The unswapped line estimate at `c = 1/4`, `ε = 1/2`. -/
@[expose] noncomputable def pairContourUnswappedError (V H : ℝ) : ℝ :=
  H * V ^ (-(1 / 4) : ℝ) * pairWidth H ^ (3 / 2 : ℝ)

/-- The swapped line estimate at `c = 1/4`, `ε = 1/2`. -/
@[expose] noncomputable def pairContourSwappedError (V H : ℝ) : ℝ :=
  H * (H / V) ^ (1 / 4 : ℝ) * pairWidth H ^ (1 / 2 : ℝ)

private theorem tendsto_pairContour_height : Tendsto height atTop atTop := by
  refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_natCast_atTop_atTop
  simp [height]

private theorem pairContour_floor_pos (n : ℕ) : 0 < height n / (log (height n)) ^ 2 := by
  have hn : 1 < height n := by unfold height; linarith [Nat.cast_nonneg (α := ℝ) n]
  exact div_pos (zero_lt_one.trans hn) (pow_pos (Real.log_pos hn) 2)

/-- An eventual estimate in `H` holds uniformly down to the selected height floor. -/
theorem eventually_pairContour_height_floor {P : ℝ → Prop} (h : ∀ᶠ H in atTop, P H) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℝ, height n / (log (height n)) ^ 2 ≤ H → P H := by
  obtain ⟨A, hA⟩ := eventually_atTop.mp h
  have hm : 0 < max A 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hs : Tendsto (fun n : ℕ ↦ n + 2) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_right n 2) tendsto_id
  filter_upwards [hs.eventually (eventually_log_power_le 2 hm),
    (tendsto_log_atTop.comp tendsto_pairContour_height).eventually_ge_atTop 1] with n hn hl H hH
  have hd : 0 < (log (height n)) ^ 2 := pow_pos (zero_lt_one.trans_le hl) 2
  have hn' : max A 1 * (log (height n)) ^ 2 ≤ height n := by
    simpa [height] using hn
  exact hA H ((le_max_left A 1).trans (((le_div_iff₀ hd).mpr hn').trans hH))

/-- The hypotheses of Lemma 5.3 with `K₀ = 3`, and the power lower bound needed
for uniform smallness of the swapped contribution. -/
theorem eventually_pairContour_scales :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℝ, height n / (log (height n)) ^ 2 ≤ H → H ≤ π * height n →
      8 < log H ∧ H / 4 ≤ squareCenter n ∧ squareCenter n ≤ H ^ 3 ∧
      log H ≤ pairWidth H ∧ pairWidth H ≤ H ^ (1 / 2 : ℝ) / 4 ∧
      H ^ (3 / 2 : ℝ) ≤ squareCenter n := by
  have hw : ∀ᶠ H : ℝ in atTop, 8 < log H ∧ pairWidth H ≤ H ^ (1 / 2 : ℝ) / 4 := by
    filter_upwards [tendsto_log_atTop.eventually_gt_atTop 8, eventually_ge_atTop (0 : ℝ),
      (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
        (show 0 < 1 / (32 * π) by positivity)] with H hlog hH hb
    rw [Real.norm_of_nonneg (show 0 ≤ log H by linarith),
      Real.norm_of_nonneg (rpow_nonneg hH _)] at hb
    constructor
    · exact hlog
    · unfold pairWidth
      calc
        _ ≤ (8 * π) * (1 / (32 * π) * H ^ (1 / 2 : ℝ)) := by gcongr
        _ = _ := by field_simp [Real.pi_ne_zero]; ring
  have hs : Tendsto (fun n : ℕ ↦ n + 2) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_add_right n 2) tendsto_id
  filter_upwards [eventually_pairContour_height_floor hw,
    tendsto_pairContour_height.eventually_ge_atTop 5184,
    hs.eventually (eventually_log_power_le 6 (show (0 : ℝ) < 1 by norm_num)),
    eventually_ge_atTop (1 : ℕ)] with n hwidth hbig hlog6 hn H hlo hhi
  let T := height n
  have hT : 0 < T := by unfold T height; positivity
  have hbig' : 5184 ≤ T := hbig
  obtain ⟨hl, hM⟩ := hwidth H hlo
  have hH1 : 1 < H :=
    (Real.log_pos_iff ((pairContour_floor_pos n).trans_le hlo).le).mp (by linarith)
  have hhn : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have Vlo : T ^ 2 / 9 ≤ squareCenter n := by
    unfold T height squareCenter
    nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have Vhi : squareCenter n ≤ T ^ 2 := by unfold T height squareCenter; nlinarith
  have hlog6' : log T ^ 6 ≤ T := by simpa [T, height] using hlog6
  have hlogT : 0 < log T := Real.log_pos (by linarith)
  have hT2 : T ^ 2 ≤ H ^ 3 := by
    have hd : 0 < log T ^ 2 := by positivity
    have hfloor : T ≤ H * log T ^ 2 := (div_le_iff₀ hd).mp hlo
    have hcube := pow_le_pow_left₀ hT.le hfloor 3
    rw [mul_pow, ← pow_mul] at hcube
    norm_num at hcube
    have hcomp := mul_le_mul_of_nonneg_left hlog6' (show 0 ≤ H ^ 3 by positivity)
    apply (mul_le_mul_iff_left₀ hT).mp
    calc
      T ^ 2 * T = T ^ 3 := by ring
      _ ≤ H ^ 3 * T := hcube.trans hcomp
  have hH4 : H ≤ 4 * T := hhi.trans (mul_le_mul_of_nonneg_right Real.pi_lt_four.le hT.le)
  have hsqrt : √H ≤ T / 36 := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    rw [← pow_two, Real.sq_sqrt (zero_lt_one.trans hH1).le]
    have hs := mul_le_mul_of_nonneg_right hbig' hT.le
    linarith
  have hVlo : H ^ (3 / 2 : ℝ) ≤ squareCenter n := by
    calc
      H ^ (3 / 2 : ℝ) = H * √H := by
        rw [Real.sqrt_eq_rpow]
        nth_rw 2 [← Real.rpow_one H]
        rw [← Real.rpow_add (zero_lt_one.trans hH1)]
        norm_num
      _ ≤ (4 * T) * (T / 36) := mul_le_mul hH4 hsqrt (Real.sqrt_nonneg _) (by positivity)
      _ = T ^ 2 / 9 := by ring
      _ ≤ _ := Vlo
  refine ⟨hl, ?_, Vhi.trans hT2, ?_, hM, hVlo⟩
  · calc
      H / 4 ≤ H := by linarith
      _ ≤ H ^ (3 / 2 : ℝ) := by
        nth_rw 1 [← Real.rpow_one H]
        exact rpow_le_rpow_of_exponent_le hH1.le (by norm_num)
      _ ≤ _ := hVlo
  · unfold pairWidth
    have hπ : (1 : ℝ) ≤ 8 * π := by linarith [Real.pi_gt_three]
    nlinarith only [mul_le_mul_of_nonneg_right hπ (show 0 ≤ log H by linarith)]

private theorem eventually_scaled_log_rpow_le (D b : ℝ) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, D * log H ^ b ≤ ε * H ^ a := by
  have h := ((isLittleO_log_rpow_rpow_atTop b ha).const_mul_left D).bound hε
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with H hh hH
  simp only [Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg hH _)] at hh
  exact (le_abs_self _).trans hh

/-- The moment, two shifted lines, and a bounded Gaussian tail are each eventually
at most `ε H`, uniformly over all retained blocks. -/
theorem eventually_pairContour_errors (B C₀ C₁ C₂ C₃ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ H : ℝ, height n / (log (height n)) ^ 2 ≤ H → H ≤ π * height n →
      C₀ * pairContourMomentError B H ≤ ε * H ∧
      C₁ * pairContourUnswappedError (squareCenter n) H ≤ ε * H ∧
      C₂ * pairContourSwappedError (squareCenter n) H ≤ ε * H ∧ C₃ ≤ ε * H := by
  have h := (eventually_scaled_log_rpow_le (|C₀| * (8 * π) ^ 2) (2 + B) one_pos hε).and
    ((eventually_scaled_log_rpow_le (|C₁| * (8 * π) ^ (3 / 2 : ℝ)) (3 / 2)
      (show (0 : ℝ) < 3 / 8 by norm_num) hε).and
    ((eventually_scaled_log_rpow_le (|C₂| * (8 * π) ^ (1 / 2 : ℝ)) (1 / 2)
      (show (0 : ℝ) < 1 / 8 by norm_num) hε).and
    (eventually_ge_atTop (C₃ / ε))))
  filter_upwards [eventually_pairContour_scales, eventually_pairContour_height_floor h] with
      n hsc herr H hlo hhi
  obtain ⟨hl, _, _, _, _, hV⟩ := hsc H hlo hhi
  obtain ⟨h₀, h₁, h₂, h₃⟩ := herr H hlo
  have hl' : 0 < log H := by linarith
  have hH : 0 < H := (pairContour_floor_pos n).trans_le hlo
  have hVpos : 0 < squareCenter n := (rpow_pos_of_pos hH _).trans_le hV
  have hM : 0 ≤ pairWidth H := by unfold pairWidth; positivity
  have hc₁ : (squareCenter n) ^ (-(1 / 4) : ℝ) ≤ H ^ (-(3 / 8) : ℝ) := by
    calc
      _ ≤ (H ^ (3 / 2 : ℝ)) ^ (-(1 / 4) : ℝ) :=
        rpow_le_rpow_of_nonpos (rpow_pos_of_pos hH _) hV (by norm_num)
      _ = _ := by rw [← rpow_mul hH.le]; norm_num
  have hc₂ : (H / squareCenter n) ^ (1 / 4 : ℝ) ≤ H ^ (-(1 / 8) : ℝ) := by
    rw [div_rpow hH.le hVpos.le, div_eq_mul_inv, ← rpow_neg hVpos.le]
    calc
      H ^ (1 / 4 : ℝ) * squareCenter n ^ (-(1 / 4) : ℝ) ≤
          H ^ (1 / 4 : ℝ) * H ^ (-(3 / 8) : ℝ) := by gcongr
      _ = _ := by rw [← rpow_add hH]; norm_num
  refine ⟨?_, ?_, ?_, (div_le_iff₀ hε).mp h₃ |>.trans_eq (mul_comm H ε)⟩
  · calc
      _ ≤ |C₀| * pairContourMomentError B H := by
        exact mul_le_mul_of_nonneg_right (le_abs_self _)
          (by unfold pairContourMomentError; positivity)
      _ = |C₀| * (8 * π) ^ 2 * log H ^ (2 + B) := by
        unfold pairContourMomentError pairWidth
        rw [rpow_add hl', rpow_two, mul_pow]
        ring
      _ ≤ _ := by simpa using h₀
  · calc
      _ ≤ |C₁| * pairContourUnswappedError (squareCenter n) H :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by unfold pairContourUnswappedError; positivity)
      _ ≤ |C₁| * (H * H ^ (-(3 / 8) : ℝ) * pairWidth H ^ (3 / 2 : ℝ)) := by
        unfold pairContourUnswappedError; gcongr
      _ = (H * H ^ (-(3 / 8) : ℝ)) * (|C₁| * (8 * π) ^ (3 / 2 : ℝ) * log H ^ (3 / 2 : ℝ)) := by
        unfold pairWidth
        rw [mul_rpow (by positivity : 0 ≤ 8 * π) hl'.le]
        ring
      _ ≤ (H * H ^ (-(3 / 8) : ℝ)) * (ε * H ^ (3 / 8 : ℝ)) := by gcongr
      _ = ε * H := by rw [rpow_neg hH.le]; field_simp [ne_of_gt (rpow_pos_of_pos hH _)]
  · calc
      _ ≤ |C₂| * pairContourSwappedError (squareCenter n) H :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (by unfold pairContourSwappedError; positivity)
      _ ≤ |C₂| * (H * H ^ (-(1 / 8) : ℝ) * pairWidth H ^ (1 / 2 : ℝ)) := by
        unfold pairContourSwappedError; gcongr
      _ = (H * H ^ (-(1 / 8) : ℝ)) * (|C₂| * (8 * π) ^ (1 / 2 : ℝ) * log H ^ (1 / 2 : ℝ)) := by
        unfold pairWidth
        rw [mul_rpow (by positivity : 0 ≤ 8 * π) hl'.le]
        ring
      _ ≤ (H * H ^ (-(1 / 8) : ℝ)) * (ε * H ^ (1 / 8 : ℝ)) := by gcongr
      _ = ε * H := by rw [rpow_neg hH.le]; field_simp [ne_of_gt (rpow_pos_of_pos hH _)]

end LegendreConjecture.OneSidedZeros
