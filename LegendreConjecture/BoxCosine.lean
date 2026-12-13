module

public import LegendreConjecture.ResonanceBox
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite resonance box forces a large cosine sum in a window. -/

@[expose] public section

namespace LegendreConjecture.OrbitResonance

open Finset
open scoped ComplexConjugate Interval

/-- If the box resonances dominate the nonresonant error, the cosine sum exceeds `B`
somewhere in the window. -/
theorem exists_box_cosine_gt {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m : κ → ℕ) (u θ d : κ → ℝ) (a H δ B : ℝ)
    (hH : 0 < H) (hδ : 0 < δ) (hB : 0 ≤ B) (hd : ∀ i, 0 ≤ d i)
    (hinj : Function.Injective (freq (m := m) u))
    (hres : ∀ i, ∀ e f : Box m, freq u e - freq u f + u i = 0 ↔
      ∀ j, (f j).val = (e j).val + if j = i then 1 else 0)
    (hgap0 : ∀ e f : Box m, freq u e - freq u f + 0 ≠ 0 →
      δ ≤ |freq u e - freq u f + 0|)
    (hgap : ∀ i, ∀ e f : Box m, freq u e - freq u f + u i ≠ 0 →
      δ ≤ |freq u e - freq u f + u i|)
    (hgt : let E := 2 / (H * δ) * (Fintype.card (Box m) : ℝ)
      B * (1 + E) < ∑ i, d i * ((m i : ℝ) / (m i + 1) - E)) :
    ∃ t ∈ Set.Icc a (a + H), B < ∑ i, d i * Real.cos (u i * t - θ i) := by
  let N : ℝ := Fintype.card (Box m)
  let E := 2 / (H * δ) * N
  change B * (1 + E) < ∑ i, d i * ((m i : ℝ) / (m i + 1) - E) at hgt
  let w := weight (freq (m := m) u) (coeff θ)
  let avg (b : ℝ) := (∫ t in a..a + H, (w t : ℂ) * phase b t) / (H : ℂ)
  have hN : 0 < N := Nat.cast_pos.mpr (Fintype.card_pos (α := Box m))
  have hphase_cont (b : ℝ) : Continuous (phase b) := by
    unfold phase
    fun_prop
  have hw : Continuous w := by
    unfold w weight orbitSum
    exact (continuous_finsetSum _ fun e _ ↦ (hphase_cont _).const_mul (coeff θ e)).norm.pow 2
  have hnorm (b t : ℝ) : ‖phase b t‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have herror (b : ℝ) (hb : ∀ e f : Box m, freq u e - freq u f + b ≠ 0 →
      δ ≤ |freq u e - freq u f + b|) :
      ‖avg b - ∑ e : Box m, ∑ f : Box m,
        if freq u e - freq u f + b = 0 then coeff θ e * conj (coeff θ f) else 0‖ ≤ N * E := by
    have h := norm_shifted_weight_average_sub_resonance_le (freq (m := m) u) (coeff θ)
      a H b δ hH hδ hb
    simpa only [avg, w, coeff, hnorm, sum_const, card_univ, nsmul_eq_mul, mul_one, N, E,
      pow_two, mul_left_comm] using h
  have hre (b φ : ℝ) : (avg b * phase φ (-1)).re =
      (∫ t in a..a + H, w t * Real.cos (b * t - φ)) / H := by
    have hcont : Continuous (fun t ↦ (w t : ℂ) * phase b t * phase φ (-1)) :=
      (Complex.continuous_ofReal.comp hw |>.mul (hphase_cont b)).mul continuous_const
    have hpoint (t : ℝ) : ((w t : ℂ) * phase b t * phase φ (-1)).re =
        w t * Real.cos (b * t - φ) := by
      rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      unfold phase
      rw [← Complex.exp_add, show Complex.I * (↑(b * t) : ℂ) +
        Complex.I * (↑(φ * -1) : ℂ) = (↑(b * t - φ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
    calc
      _ = (∫ t in a..a + H, (w t : ℂ) * phase b t * phase φ (-1)).re / H := by
        dsimp only [avg]
        rw [div_mul_eq_mul_div, ← intervalIntegral.integral_mul_const]
        exact RCLike.div_re_ofReal (K := ℂ)
      _ = _ := by
        change Complex.reCLM (∫ t in a..a + H, (w t : ℂ) * phase b t * phase φ (-1)) / H = _
        rw [← Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable a (a + H))]
        simp only [Complex.reCLM_apply, hpoint]
  have hweight : (∫ t in a..a + H, w t) / H ≤ N * (1 + E) := by
    have h := herror 0 hgap0
    simp only [add_zero, unshifted_resonance_sum u θ hinj] at h
    have hreal := (Complex.re_le_norm _).trans h
    have hzero : (avg 0).re = (∫ t in a..a + H, w t) / H := by
      simpa [phase] using hre 0 0
    rw [Complex.sub_re, Complex.natCast_re, hzero] at hreal
    linarith only [hreal]
  have hcos (i : κ) : N * ((m i : ℝ) / (m i + 1) - E) ≤
      (∫ t in a..a + H, w t * Real.cos (u i * t - θ i)) / H := by
    let z : ℂ := (Fintype.card (Box m) : ℂ) * ((m i : ℂ) / (m i + 1))
    have h := herror (u i) (hgap i)
    rw [shifted_resonance_sum u θ i (hres i)] at h
    change ‖avg (u i) - z * phase (θ i) 1‖ ≤ N * E at h
    have hcancel : phase (θ i) 1 * phase (θ i) (-1) = 1 := by
      simp [phase, ← Complex.exp_add]
    have hrot : ‖avg (u i) * phase (θ i) (-1) - z‖ ≤ N * E := by
      calc
        _ = ‖(avg (u i) - z * phase (θ i) 1) * phase (θ i) (-1)‖ := by
          rw [sub_mul, mul_assoc z, hcancel, mul_one]
        _ ≤ _ := by simpa only [norm_mul, hnorm, mul_one] using h
    have hreal := (Complex.abs_re_le_norm _).trans hrot
    rw [Complex.sub_re, hre] at hreal
    have hz : z.re = N * ((m i : ℝ) / (m i + 1)) := by
      simp only [z, N, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hz] at hreal
    have hlow := (abs_le.mp hreal).1
    linarith only [hlow]
  apply exists_cosine_sum_gt_of_weighted_average_gt (freq (m := m) u) (coeff θ) d u θ a H B hH
  change B * ((∫ t in a..a + H, w t) / H) <
    (∫ t in a..a + H, w t * ∑ i, d i * Real.cos (u i * t - θ i)) / H
  calc
    _ ≤ B * (N * (1 + E)) := mul_le_mul_of_nonneg_left hweight hB
    _ = N * (B * (1 + E)) := by ring
    _ < N * ∑ i, d i * ((m i : ℝ) / (m i + 1) - E) := mul_lt_mul_of_pos_left hgt hN
    _ = ∑ i, d i * (N * ((m i : ℝ) / (m i + 1) - E)) := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ ↦ mul_left_comm _ _ _
    _ ≤ ∑ i, d i * ((∫ t in a..a + H, w t * Real.cos (u i * t - θ i)) / H) :=
      sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcos i) (hd i)
    _ = _ := by
      have hIntegral : (∫ t in a..a + H, w t * ∑ i, d i * Real.cos (u i * t - θ i)) =
          ∑ i, ∫ t in a..a + H, d i * (w t * Real.cos (u i * t - θ i)) := by
        simp_rw [mul_sum, mul_left_comm (w _)]
        exact intervalIntegral.integral_finsetSum fun i _ ↦ by
          have hcont : Continuous (fun t : ℝ ↦ Real.cos (u i * t - θ i)) := by fun_prop
          exact ((hw.mul hcont).const_mul (d i)).intervalIntegrable _ _
      rw [hIntegral, sum_div]
      simp only [intervalIntegral.integral_const_mul, mul_div_assoc]

end LegendreConjecture.OrbitResonance

/-- info: 'LegendreConjecture.OrbitResonance.exists_box_cosine_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OrbitResonance.exists_box_cosine_gt
