module

public import LegendreConjecture.OneSidedZeros
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cellwise bounds for the negative kernel beyond radius one. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Real

private theorem neg_fullKernel_eq {u : ℝ} (hu : 1 < |u|) :
    -fullKernel u = sin (π * |u|) ^ 2 / (π ^ 2 * (|u| ^ 2 * (|u| ^ 2 - 1))) := by
  have hkernel : fullKernel u = (1 - cos (2 * π * u)) / (2 * π ^ 2 * u ^ 2 * (1 - u ^ 2)) :=
    integral_oneSidedKernel_eq u hu
  have hcos : cos (2 * π * u) = cos (2 * (π * |u|)) := by
    rw [← cos_abs (x := 2 * π * u), abs_mul,
      abs_of_nonneg (show 0 ≤ 2 * π by positivity), mul_assoc]
  rw [hkernel, hcos, ← sq_abs u, cos_two_mul_eq_one_sub,
    show 1 - |u| ^ 2 = -(|u| ^ 2 - 1) by ring, mul_neg, div_neg, neg_neg,
    show 1 - (1 - 2 * sin (π * |u|) ^ 2) = 2 * sin (π * |u|) ^ 2 by ring,
    show 2 * π ^ 2 * |u| ^ 2 * (|u| ^ 2 - 1) =
      2 * (π ^ 2 * (|u| ^ 2 * (|u| ^ 2 - 1))) by ring,
    mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Bound the negative kernel on a cell of width `1 / 2048` beyond radius one. -/
theorem near_cell
    (hsin : ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      |sin (π * t)| ≤ π * t * (1 - (164 / 100) * t ^ 2 + (82 / 100) * t ^ 4))
    (j : ℕ) (u : ℝ) (hu : 1 < |u|) (hl : 1 + (j : ℝ) / 2048 ≤ |u|)
    (hr : |u| ≤ 1 + ((j : ℝ) + 1) / 2048) :
    let d : ℕ := min (j % 2048) (2047 - j % 2048)
    let x := 1 + (j : ℝ) / 2048
    let l := (d : ℝ) / 2048
    let r := ((d : ℝ) + 1) / 2048
    let a := 1 - (164 / 100) * l ^ 2 + (82 / 100) * r ^ 4
    (-fullKernel u ≤ if j < 1024 then r * a ^ 2 / (x ^ 2 * (x + 1))
      else r ^ 2 * a ^ 2 / (x ^ 2 * (x ^ 2 - 1))) := by
  intro d x l r a
  let v := |u|
  let k : ℕ := 1 + j / 2048
  let m := j % 2048
  let t := if m < 1024 then v - (k : ℝ) else ((k + 1 : ℕ) : ℝ) - v
  change x ≤ v at hl
  change v ≤ 1 + ((j : ℝ) + 1) / 2048 at hr
  have hm : m < 2048 := Nat.mod_lt _ (by decide)
  have hj : (j : ℝ) = 2048 * ((j / 2048 : ℕ) : ℝ) + (m : ℝ) := by
    exact_mod_cast (Nat.div_add_mod j 2048).symm
  have hx : 1 + (j : ℝ) / 2048 = (k : ℝ) + (m : ℝ) / 2048 := by
    simp only [k, Nat.cast_add, Nat.cast_one]
    linarith only [hj]
  have hleft : (k : ℝ) + (m : ℝ) / 2048 ≤ v := by simpa only [x, hx] using hl
  have hright : v ≤ (k : ℝ) + ((m : ℝ) + 1) / 2048 := by
    linarith only [hx, hr]
  obtain ⟨hlt, htr, hrhalf⟩ : l ≤ t ∧ t ≤ r ∧ r ≤ 1 / 2 := by
    by_cases hm' : m < 1024
    · have hd : d = m := min_eq_left (by omega : m ≤ 2047 - m)
      have hm_real : (m : ℝ) ≤ 1023 := by exact_mod_cast (show m ≤ 1023 by omega)
      simp only [l, r, t, ite_eq_left hm', hd]
      exact ⟨by linarith only [hleft], by linarith only [hright], by linarith only [hm_real]⟩
    · have hd : d = 2047 - m := min_eq_right (by omega : 2047 - m ≤ m)
      have hcast : (d : ℝ) = 2047 - (m : ℝ) := by
        rw [hd, Nat.cast_sub (by omega : m ≤ 2047), Nat.cast_ofNat]
      have hm_real : (1024 : ℝ) ≤ m := by exact_mod_cast (show 1024 ≤ m by omega)
      simp only [l, r, t, ite_eq_right hm', hcast, Nat.cast_add, Nat.cast_one]
      exact ⟨by linarith only [hright], by linarith only [hleft], by linarith only [hm_real]⟩
  have hl₀ : 0 ≤ l := by positivity
  have ht₀ : 0 ≤ t := hl₀.trans hlt
  have hfold : |sin (π * v)| = |sin (π * t)| := by
    dsimp only [t]
    split_ifs
    · rw [show π * v = π * (v - (k : ℝ)) + (k : ℝ) * π by ring, sin_add_nat_mul_pi]
      simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    · rw [show π * v = ((k + 1 : ℕ) : ℝ) * π - π * (((k + 1 : ℕ) : ℝ) - v) by ring,
        sin_nat_mul_pi_sub]
      simp only [abs_neg, abs_mul, abs_pow, abs_one, one_pow, one_mul]
  have hpoly : 1 - (164 / 100) * t ^ 2 + (82 / 100) * t ^ 4 ≤ a := by
    have hsq := pow_le_pow_left₀ hl₀ hlt 2
    have hfour := pow_le_pow_left₀ ht₀ htr 4
    dsimp only [a]
    linarith only [hsq, hfour]
  have hs : |sin (π * v)| ≤ π * t * a := by
    rw [hfold]
    exact (hsin t ht₀ (htr.trans hrhalf)).trans
      (mul_le_mul_of_nonneg_left hpoly (by positivity))
  have hs_sq : sin (π * v) ^ 2 ≤ π ^ 2 * (t ^ 2 * a ^ 2) := calc
    _ = |sin (π * v)| ^ 2 := (sq_abs _).symm
    _ ≤ (π * t * a) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
    _ = _ := by ring
  have hv : 1 < v := hu
  have hkernel : -fullKernel u ≤ (t ^ 2 * a ^ 2) / (v ^ 2 * (v ^ 2 - 1)) := by
    have hv_sq : 1 < v ^ 2 := one_lt_pow₀ hv (by decide)
    rw [neg_fullKernel_eq hu]
    change sin (π * v) ^ 2 / (π ^ 2 * (v ^ 2 * (v ^ 2 - 1))) ≤ _
    calc
      _ ≤ (π ^ 2 * (t ^ 2 * a ^ 2)) / (π ^ 2 * (v ^ 2 * (v ^ 2 - 1))) :=
        div_le_div_of_nonneg_right hs_sq
          (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hv_sq.le)))
      _ = _ := mul_div_mul_left _ _ (pow_ne_zero _ pi_ne_zero)
  have hx₀ : 0 ≤ x := by positivity
  have hsq : x ^ 2 ≤ v ^ 2 := pow_le_pow_left₀ hx₀ hl 2
  refine hkernel.trans ?_
  split_ifs with hj'
  · have hm' : m < 1024 := by dsimp only [m]; omega
    have hk : k = 1 := by dsimp only [k]; omega
    have ht : t = v - 1 := by simp only [t, ite_eq_left hm', hk, Nat.cast_one]
    rw [ht, show (v - 1) ^ 2 * a ^ 2 = ((v - 1) * a ^ 2) * (v - 1) by ring,
      show v ^ 2 * (v ^ 2 - 1) = (v ^ 2 * (v + 1)) * (v - 1) by ring,
      mul_div_mul_right _ _ (sub_ne_zero.mpr hv.ne')]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (ht ▸ htr) (sq_nonneg _)) (by positivity)
      (mul_le_mul hsq (add_le_add hl le_rfl) (by positivity) (sq_nonneg _))
  · have hx_gt : 1 < x := lt_add_of_pos_right 1
      (div_pos (Nat.cast_pos.mpr (by omega : 0 < j)) (by norm_num))
    have hx_sq : 1 < x ^ 2 := one_lt_pow₀ hx_gt (by decide)
    have hden : 0 < x ^ 2 * (x ^ 2 - 1) :=
      mul_pos (zero_lt_one.trans hx_sq) (sub_pos.mpr hx_sq)
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht₀ htr 2) (sq_nonneg _)) hden
      (mul_le_mul hsq (sub_le_sub_right hsq 1) (sub_nonneg.mpr hx_sq.le) (sq_nonneg _))

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.near_cell' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.near_cell
