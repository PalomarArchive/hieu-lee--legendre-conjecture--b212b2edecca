module

public import LegendreConjecture.SpectralBox
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A uniform error bound for the pole contribution to the explicit formula. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Real MeasureTheory

/-- The pole term for the profile `f` at the scaled cutoff `t`. -/
@[expose] noncomputable def poleContribution (f : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  sqrt (squareCenter n) * ∫ v in (-1 : ℝ)..1, f v * kernel (height n * v) t

/-- A normalized cosine density with finite cubic moment gives a uniform pole error bound. -/
theorem poleContribution_error {f : ℝ → ℝ} (hf : Continuous f)
    (hφ : Integrable (cosineDensity f)) (hone : (∫ v, cosineDensity f v) = 1)
    (hm : Integrable (fun v ↦ (1 + |v|) ^ 3 * |cosineDensity f v|)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (t : ℝ), 0 ≤ t → ∀ w : ℝ, 0 ≤ w → w ≤ 1 → w ≤ 2 * t →
      w * |poleContribution f n t - 1| ≤ K / height n := by
  let M := ∫ v, (1 + |v|) ^ 3 * |cosineDensity f v|
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ by positivity
  refine ⟨2 * M + 2, by positivity, ?_⟩
  intro n t ht0 w hw hw1 hwt
  have hT : 0 < height n := by unfold height; positivity
  have hV : 0 ≤ t * height n := mul_nonneg ht0 hT.le
  let S := softIndicator (cosineDensity f) (t * height n) 0
  have hbox : |S - 1| ≤ M / (1 + t * height n) ^ 3 := by
    simpa only [ite_eq_left hV, zero_sub, abs_neg, abs_of_nonneg hV] using
      abs_softIndicator_sub_le hφ hone hm hV (le_refl (0 : ℝ))
  have hden : w * height n ≤ 2 * (1 + t * height n) ^ 3 := by
    have hpow := le_self_pow₀ (le_add_of_nonneg_right hV) (by decide : (3 : ℕ) ≠ 0)
    linarith only [hpow, mul_le_mul_of_nonneg_right hwt hT.le]
  have htail : w * |S - 1| ≤ 2 * M / height n := by
    refine (mul_le_mul_of_nonneg_left hbox hw).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hT]
    linarith only [mul_le_mul_of_nonneg_right hden hM]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlow : (n : ℝ) ≤ sqrt (squareCenter n) := by
    apply le_sqrt_of_sq_le
    unfold squareCenter
    linarith only [hn]
  have hupp : sqrt (squareCenter n) ≤ height n := by
    refine sqrt_le_iff.mpr ⟨hT.le, ?_⟩
    unfold squareCenter height
    nlinarith only [hn]
  let r := sqrt (squareCenter n) / height n
  have hr : 0 ≤ r := div_nonneg (sqrt_nonneg _) hT.le
  have hr' : r ≤ 1 := (div_le_one hT).2 hupp
  have hscale : |r - 1| ≤ 2 / height n := by
    rw [show r - 1 = (sqrt (squareCenter n) - height n) / height n by
      rw [sub_div, div_self hT.ne']]
    rw [abs_div, abs_of_pos hT, abs_of_nonpos (sub_nonpos.mpr hupp)]
    apply div_le_div_of_nonneg_right _ hT.le
    unfold height
    linarith only [hlow]
  have hpole : poleContribution f n t = r * S := by
    unfold poleContribution r S
    rw [softIndicator_cosineDensity hf n ht0]
    simp only [zero_mul, cos_zero, mul_one]
    rw [← mul_assoc, div_mul_cancel₀ _ hT.ne']
  rw [hpole, show r * S - 1 = r * (S - 1) + (r - 1) by ring]
  calc
    _ ≤ w * (|r * (S - 1)| + |r - 1|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hw
    _ ≤ w * |S - 1| + |r - 1| := by
      rw [mul_add, abs_mul, abs_of_nonneg hr]
      exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hr') hw)
        (mul_le_of_le_one_left (abs_nonneg _) hw1)
    _ ≤ 2 * M / height n + 2 / height n := add_le_add htail hscale
    _ = _ := (add_div _ _ _).symm

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.poleContribution_error' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.poleContribution_error
