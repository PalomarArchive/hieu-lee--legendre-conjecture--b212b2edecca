module

public import LegendreConjecture.CurvatureBound

import all LegendreConjecture.MontgomeryBend
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The normalized Montgomery bend is minimized at the least admissible width. -/

public section
noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Real intervalIntegral

private theorem sinh_width_le {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ht : t ∈ Set.Icc 0 a) : sinh (2 * (a - t)) / a ≤ sinh (2 * (b - t)) / b := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) sinh := by
    apply MonotoneOn.convexOn_of_deriv (convex_Ici _) continuous_sinh.continuousOn
      differentiable_sinh.differentiableOn
    rw [Real.deriv_sinh]
    intro x hx y hy hxy
    have hx₀ : 0 ≤ x := Set.mem_Ici.mp (interior_subset hx)
    have hy₀ : 0 ≤ y := Set.mem_Ici.mp (interior_subset hy)
    exact cosh_le_cosh.mpr (by rwa [abs_of_nonneg hx₀, abs_of_nonneg hy₀])
  have hb := ha.trans_le hab
  have hq₀ : 0 ≤ a / b := div_nonneg ha.le hb.le
  have hq₁ : a / b ≤ 1 := (div_le_one hb).2 hab
  have hx : 0 ≤ 2 * (b - t) := mul_nonneg (by norm_num) (sub_nonneg.mpr (ht.2.trans hab))
  have hscale : 2 * (a - t) ≤ (a / b) * (2 * (b - t)) := by
    have hcancel := div_mul_cancel₀ a hb.ne'
    have ht' := mul_le_of_le_one_left ht.1 hq₁
    linarith only [hcancel, ht']
  have hchord := hconv.2 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (Set.mem_Ici.mpr hx)
    (sub_nonneg.mpr hq₁) hq₀ (sub_add_cancel _ _)
  simp only [smul_eq_mul, mul_zero, zero_add, sinh_zero] at hchord
  apply (div_le_iff₀ ha).2
  calc
    sinh (2 * (a - t)) ≤ sinh ((a / b) * (2 * (b - t))) := sinh_le_sinh.mpr hscale
    _ ≤ (a / b) * sinh (2 * (b - t)) := hchord
    _ = sinh (2 * (b - t)) / b * a := by ring

/-- The Montgomery bend divided by its width is nondecreasing on positive widths. -/
theorem montgomeryBend_div_mono {ι : Type*} (S : Finset ι) (m u : ι → ℝ) (y : ℝ)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    montgomeryBend S m u y a / a ≤ montgomeryBend S m u y b / b := by
  let c i := m i * cos (u i * y)
  let s i := m i * sin (u i * y)
  let G t := cosineGram S c u 1 t + cosineGram S s u 1 t
  let f a t := 4 * (sinh (2 * (a - t)) / a) * G t
  have hG (t : ℝ) : 0 ≤ G t := add_nonneg (cosineGram_nonneg S c u 1 t)
    (cosineGram_nonneg S s u 1 t)
  have hf (a : ℝ) : Continuous (f a) :=
    (by fun_prop : Continuous (fun t : ℝ ↦ 4 * (sinh (2 * (a - t)) / a))).mul
      ((continuous_cosineGram S c u 1).add (continuous_cosineGram S s u 1))
  have heq (a : ℝ) : montgomeryBend S m u y a / a = ∫ t in (0 : ℝ)..a, f a t := by
    calc
      _ = ∫ t in (0 : ℝ)..1, a * f a (a * t) := by
        rw [montgomeryBend_eq_integral, ← integral_div]
        apply integral_congr
        intro t _
        have hphase (d : ℝ) : a * d * t = d * (a * t) := by ring
        have hGram (v : ι → ℝ) : cosineGram S v u a t = cosineGram S v u 1 (a * t) := by
          simp only [cosineGram, one_mul, hphase]
        simp only [f, G, c, s, hGram,
          show 2 * a * (1 - t) = 2 * (a - a * t) by ring]
        ring
      _ = _ := by
        rw [integral_const_mul]
        simpa only [smul_eq_mul, mul_zero, mul_one] using
          smul_integral_comp_mul_left (a := (0 : ℝ)) (b := (1 : ℝ)) (f a) a
  rw [heq a, heq b]
  calc
    _ ≤ ∫ t in (0 : ℝ)..a, f b t := by
      apply integral_mono_on ha.le ((hf a).intervalIntegrable _ _)
        ((hf b).intervalIntegrable _ _)
      intro t ht
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sinh_width_le ha hab ht) (by norm_num)) (hG t)
    _ ≤ _ := by
      rw [← integral_add_adjacent_intervals ((hf b).intervalIntegrable 0 a)
        ((hf b).intervalIntegrable a b)]
      refine le_add_of_nonneg_right (integral_nonneg hab fun t ht ↦ ?_)
      have hw := sinh_nonneg_iff.mpr (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ))
        (sub_nonneg.mpr ht.2))
      exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg hw (ha.trans_le hab).le)) (hG t)

/-- A normalized square-bend bound at some admissible width holds at the minimum width. -/
theorem squareBend_width_iff (n : ℕ) (c : ℝ) :
    let T := height n
    (∃ a > 0, (log T) ^ 4 ≤ a * T ∧ squareBend n a / (4 * a * T) ≤ c) ↔
      squareBend n ((log T) ^ 4 / T) / (4 * ((log T) ^ 4 / T) * T) ≤ c := by
  intro T
  let a₀ := (log T) ^ 4 / T
  change _ ↔ squareBend n a₀ / (4 * a₀ * T) ≤ c
  have hT : 1 < T := by
    dsimp [T, height]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hT₀ := zero_lt_one.trans hT
  have hlog := log_pos hT
  have ha₀ : 0 < a₀ := div_pos (pow_pos hlog _) hT₀
  have hwidth : a₀ * T = (log T) ^ 4 := div_mul_cancel₀ _ hT₀.ne'
  constructor
  · rintro ⟨a, _, ha, hc⟩
    have hab : a₀ ≤ a := (div_le_iff₀ hT₀).2 ha
    have hmono : squareBend n a₀ / a₀ ≤ squareBend n a / a := by
      unfold squareBend
      exact montgomeryBend_div_mono _ _ _ _ ha₀ hab
    have hnorm (w : ℝ) : squareBend n w / w / (4 * T) = squareBend n w / (4 * w * T) := by
      rw [div_div, ← mul_assoc, mul_comm w (4 : ℝ)]
    rw [← hnorm] at hc ⊢
    exact (div_le_div_of_nonneg_right hmono (by positivity)).trans hc
  · intro hc
    exact ⟨a₀, ha₀, hwidth.ge, hc⟩

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.montgomeryBend_div_mono' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.montgomeryBend_div_mono

/-- info: 'LegendreConjecture.OneSidedZeros.squareBend_width_iff' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.squareBend_width_iff
