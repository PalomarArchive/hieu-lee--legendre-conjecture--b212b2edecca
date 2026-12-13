module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Algebra.Group.EvenFunction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Cosine powers from integer samples
-/

@[expose] public section

noncomputable section

namespace LegendreConjecture.ExactCosineCriterion

/-- Average the values one unit to either side of the input. -/
def cosineSampleStep (f : ℝ → ℝ) (b : ℝ) : ℝ :=
  (f (b + 1) + f (b - 1)) / 2

private theorem mul_sinc_eq_sin_div {v : ℝ} (hv : v ≠ 0) (b : ℝ) :
    b * Real.sinc (b * v) = Real.sin (b * v) / v := by
  by_cases hb : b = 0
  · simp [hb]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hb hv)]
    field_simp

theorem cosineSampleStep_sinc (v b : ℝ) :
    cosineSampleStep (fun x ↦ x * Real.sinc (x * v)) b =
      Real.cos v * (b * Real.sinc (b * v)) := by
  by_cases hv : v = 0
  · simp [cosineSampleStep, hv]
  · rw [cosineSampleStep, mul_sinc_eq_sin_div hv (b + 1),
      mul_sinc_eq_sin_div hv (b - 1), mul_sinc_eq_sin_div hv b,
      add_mul, sub_mul, one_mul, Real.sin_add, Real.sin_sub]
    ring

variable {ι : Type*} [Fintype ι] {D : ℝ → ℝ} {w u : ι → ℝ}

theorem odd_of_sinc_sum
    (hD : ∀ b, D b = ∑ i, w i * (b * Real.sinc (b * u i))) :
    Function.Odd D := by
  intro b
  rw [hD (-b), hD b, ← Finset.sum_neg_distrib]
  simp only [neg_mul, Real.sinc_neg, mul_neg]

theorem iterate_cosineSampleStep_apply
    (hD : ∀ b, D b = ∑ i, w i * (b * Real.sinc (b * u i)))
    (k : ℕ) (b : ℝ) :
    (cosineSampleStep^[k] D) b =
      ∑ i, w i * Real.cos (u i) ^ k * (b * Real.sinc (b * u i)) := by
  induction k generalizing b with
  | zero => simpa using hD b
  | succ k ih =>
    rw [Function.iterate_succ_apply', cosineSampleStep, ih, ih,
      div_eq_mul_inv, ← Finset.sum_add_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    calc
      _ = (w i * Real.cos (u i) ^ k) *
          cosineSampleStep (fun x ↦ x * Real.sinc (x * u i)) b := by
            unfold cosineSampleStep
            ring
      _ = _ := by rw [cosineSampleStep_sinc, pow_succ]; ring

theorem iterate_cosineSampleStep_one
    (hD : ∀ b, D b = ∑ i, w i * (b * Real.sinc (b * u i))) (k : ℕ) :
    (cosineSampleStep^[k] D) 1 = ∑ i, w i * Real.sinc (u i) * Real.cos (u i) ^ k := by
  simpa only [one_mul, mul_right_comm] using iterate_cosineSampleStep_apply hD k 1

/-- The iterate at an integer depends only on the samples within distance `k`. -/
theorem iterate_cosineSampleStep_congr {D E : ℝ → ℝ} (k : ℕ) (j : ℤ)
    (h : ∀ m : ℤ, j - (k : ℤ) ≤ m → m ≤ j + (k : ℤ) → D (m : ℝ) = E (m : ℝ)) :
    (cosineSampleStep^[k] D) (j : ℝ) = (cosineSampleStep^[k] E) (j : ℝ) := by
  induction k generalizing j with
  | zero => exact h j (by simp) (by simp)
  | succ k ih =>
    have hplus := ih (j + 1) fun m hlo hhi ↦ h m (by omega) (by omega)
    have hminus := ih (j - 1) fun m hlo hhi ↦ h m (by omega) (by omega)
    simp only [Int.cast_add, Int.cast_sub, Int.cast_one] at hplus hminus
    simp only [Function.iterate_succ_apply', cosineSampleStep, hplus, hminus]

theorem iterate_cosineSampleStep_one_congr {D E : ℝ → ℝ} (k : ℕ)
    (h : ∀ j : ℤ, |j| ≤ (k : ℤ) + 1 → D (j : ℝ) = E (j : ℝ)) :
    (cosineSampleStep^[k] D) 1 = (cosineSampleStep^[k] E) 1 := by
  have heq := iterate_cosineSampleStep_congr (D := D) (E := E) k 1 fun j hlo hhi ↦
    h j (abs_le.mpr ⟨by omega, by omega⟩)
  simpa only [Int.cast_one] using heq

/-- For odd functions, the samples at `1, …, k + 1` determine the iterate at `1`. -/
theorem iterate_cosineSampleStep_one_congr_of_odd {D E : ℝ → ℝ}
    (hD : Function.Odd D) (hE : Function.Odd E) (k : ℕ)
    (h : ∀ j : ℤ, 1 ≤ j → j ≤ (k : ℤ) + 1 → D (j : ℝ) = E (j : ℝ)) :
    (cosineSampleStep^[k] D) 1 = (cosineSampleStep^[k] E) 1 := by
  apply iterate_cosineSampleStep_one_congr k
  intro j hj
  obtain ⟨hlo, hhi⟩ := abs_le.mp hj
  rcases lt_trichotomy j 0 with hneg | rfl | hpos
  · have hn := h (-j) (by omega) (by omega)
    rw [Int.cast_neg, hD (j : ℝ), hE (j : ℝ), neg_inj] at hn
    exact hn
  · simp only [Int.cast_zero, hD.map_zero, hE.map_zero]
  · exact h j (by omega) hhi

end LegendreConjecture.ExactCosineCriterion

/--
info: 'LegendreConjecture.ExactCosineCriterion.odd_of_sinc_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.odd_of_sinc_sum

/--
info: 'LegendreConjecture.ExactCosineCriterion.iterate_cosineSampleStep_one' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.iterate_cosineSampleStep_one

/--
info: 'LegendreConjecture.ExactCosineCriterion.iterate_cosineSampleStep_one_congr_of_odd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.ExactCosineCriterion.iterate_cosineSampleStep_one_congr_of_odd
