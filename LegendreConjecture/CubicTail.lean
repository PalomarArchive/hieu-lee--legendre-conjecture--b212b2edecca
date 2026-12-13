module

public import LegendreConjecture.ShellEnergy
public import LegendreConjecture.OneSidedZeros
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A cubic bound on the exterior tail of the one-sided kernel. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Finset Real

private theorem band_mass_of_unit_bins {ι : Type*} (S : Finset ι) (b u : ι → ℝ)
    {B H : ℝ} (hB : 0 ≤ B) (hH : 0 ≤ H) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hbin : ∀ x : ℝ, (∑ i ∈ S with x ≤ u i ∧ u i ≤ x + 1, b i) ≤ B)
    (x : ℝ) : (∑ i ∈ S with x ≤ u i ∧ u i ≤ x + H, b i) ≤ (H + 1) * B := by
  let T := S.filter fun i ↦ x ≤ u i ∧ u i ≤ x + H
  let k (i : ι) := ⌊u i - x⌋₊
  let m := ⌊H⌋₊ + 1
  have hk (i : ι) (hi : i ∈ T) : k i ∈ range m :=
    mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (by linarith only [(mem_filter.mp hi).2.2])))
  have hpart (j : ℕ) : (∑ i ∈ T with k i = j, b i) ≤ B := by
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ ↦ hb i (mem_filter.mp hi).1)).trans
      (hbin (x + j))
    intro i hi
    obtain ⟨hiT, rfl⟩ := mem_filter.mp hi
    have hlo : (k i : ℝ) ≤ u i - x := Nat.floor_le (sub_nonneg.mpr (mem_filter.mp hiT).2.1)
    have hhi : u i - x < (k i : ℝ) + 1 := Nat.lt_floor_add_one _
    exact mem_filter.mpr ⟨(mem_filter.mp hiT).1, by linarith only [hlo], by linarith only [hhi]⟩
  change (∑ i ∈ T, b i) ≤ _
  rw [← sum_fiberwise_of_maps_to hk]
  apply (sum_le_sum (fun j _ ↦ hpart j)).trans
  rw [sum_const, card_range, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hB
  simpa only [m, Nat.cast_add, Nat.cast_one] using
    add_le_add_left (Nat.floor_le hH) (1 : ℝ)

private theorem neg_fullKernel_le {H v : ℝ} (hH : 2 ≤ H) (hv : H < |v|) :
    -fullKernel v ≤ 1 / (H ^ 2 * v ^ 2) := by
  have hH0 : 0 < H := by linarith only [hH]
  have hH2 : 4 ≤ H ^ 2 := by nlinarith only [hH, sq_nonneg (H - 2)]
  have hv2 : H ^ 2 ≤ v ^ 2 := by
    rw [← sq_abs v]
    exact pow_le_pow_left₀ hH0.le hv.le 2
  have hv0 : 0 < v ^ 2 := by linarith only [hH2, hv2]
  have hπ : 2 ≤ π ^ 2 := by nlinarith only [pi_gt_three, sq_nonneg (π - 3)]
  have hgap : H ^ 2 ≤ π ^ 2 * (v ^ 2 - 1) := calc
    _ ≤ 2 * (v ^ 2 - 1) := by linarith only [hH2, hv2]
    _ ≤ _ := mul_le_mul_of_nonneg_right hπ (by linarith only [hH2, hv2])
  have hden : 2 * (H ^ 2 * v ^ 2) ≤ 2 * π ^ 2 * v ^ 2 * (v ^ 2 - 1) := calc
    _ = (2 * v ^ 2) * H ^ 2 := by ring
    _ ≤ (2 * v ^ 2) * (π ^ 2 * (v ^ 2 - 1)) :=
      mul_le_mul_of_nonneg_left hgap (by positivity)
    _ = _ := by ring
  have hkernel : fullKernel v = (1 - cos (2 * π * v)) / (2 * π ^ 2 * v ^ 2 * (1 - v ^ 2)) :=
    integral_oneSidedKernel_eq v ((by linarith only [hH] : 1 < H).trans hv)
  rw [hkernel, show 1 - v ^ 2 = -(v ^ 2 - 1) by ring, mul_neg, div_neg, neg_neg]
  calc
    _ ≤ 2 / (2 * (H ^ 2 * v ^ 2)) :=
      div_le_div₀ (by norm_num) (by linarith only [neg_one_le_cos (2 * π * v)])
        (by positivity) hden
    _ = _ := by ring

/-- Unit-bin mass controls the negative contribution beyond distance `H`. -/
theorem cubic_tail {ι : Type*} (S : Finset ι) (b u : ι → ℝ) {B H : ℝ}
    (hB : 0 ≤ B) (hH : 2 ≤ H) (hb : ∀ i ∈ S, 0 ≤ b i) (hu : ∀ i ∈ S, H < |u i|)
    (hbin : ∀ x : ℝ, (∑ i ∈ S with x ≤ u i ∧ u i ≤ x + 1, b i) ≤ B) :
    -(100 * B / H ^ 3) ≤ ∑ i ∈ S, b i * fullKernel (u i) := by
  have hH0 : 0 < H := by linarith only [hH]
  have hscaled (x : ℝ) :
      (∑ i ∈ S with x ≤ u i / H ∧ u i / H ≤ x + 1, b i) ≤ (H + 1) * B := by
    simpa only [le_div_iff₀ hH0, div_le_iff₀ hH0, add_mul, one_mul] using
      band_mass_of_unit_bins S b u hB hH0.le hb hbin (x * H)
  have hfar (i : ι) (hi : i ∈ S) : 1 < |u i / H| := by
    rw [abs_div, abs_of_pos hH0, lt_div_iff₀ hH0, one_mul]
    exact hu i hi
  have hmass := exterior_mass_of_bins S b (fun i ↦ u i / H) hb (by positivity) hscaled hfar
  rw [neg_le, ← sum_neg_distrib]
  calc
    _ ≤ ∑ i ∈ S, (1 / H ^ 4) * (b i / (u i / H) ^ 2) := by
      apply sum_le_sum
      intro i hi
      calc
        -(b i * fullKernel (u i)) = b i * (-fullKernel (u i)) := (mul_neg ..).symm
        _ ≤ b i * (1 / (H ^ 2 * u i ^ 2)) :=
          mul_le_mul_of_nonneg_left (neg_fullKernel_le hH (hu i hi)) (hb i hi)
        _ = _ := by
          have hui : u i ≠ 0 := abs_pos.mp (hH0.trans (hu i hi))
          field_simp [hH0.ne', hui]
    _ = (1 / H ^ 4) * ∑ i ∈ S, b i / (u i / H) ^ 2 := (mul_sum ..).symm
    _ ≤ (1 / H ^ 4) * (4 * ((H + 1) * B)) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = (4 * (H + 1) / H) * B / H ^ 3 := by field_simp [hH0.ne']
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ hB
      apply (div_le_iff₀ hH0).2
      linarith only [hH]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.cubic_tail' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.cubic_tail
