module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite grid for counting indices with a large value at some cutoff. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Finset

/-- A uniform fixed-cutoff count bounds the number of indices large anywhere in the interval. -/
theorem cutoff_grid {ι : Type*} (S : Finset ι) (F : ι → ℝ → ℝ) {N B δ K : ℝ}
    (hN : 0 < N) (hB : 1 ≤ B) (hd : 0 < δ) (hd1 : δ ≤ 1) (hscale : 4 * B ≤ δ * N)
    (hinc : ∀ n ∈ S, ∀ v w : ℝ, 0 ≤ v → v ≤ w → w ≤ 32 * N →
      |F n w - F n v| ≤ (w - v + 1) * B)
    (hfixed : ∀ v : ℝ, 0 ≤ v → v ≤ 32 * N →
      ((S.filter fun n ↦ δ * N / 2 ≤ |F n v|).card : ℝ) ≤ K)
    (hlarge : ∀ n ∈ S, ∃ w : ℝ, 0 ≤ w ∧ w ≤ 32 * N ∧ δ * N ≤ |F n w|) :
    (S.card : ℝ) ≤ (129 * B / δ) * K := by
  classical
  have hBpos : 0 < B := zero_lt_one.trans_le hB
  let mesh := δ * N / (4 * B)
  let R := 128 * B / δ
  let grid := range (⌊R⌋₊ + 1)
  let bad (j : ℕ) := S.filter fun n ↦ δ * N / 2 ≤ |F n ((j : ℝ) * mesh)|
  have hmesh : 0 < mesh := by dsimp [mesh]; positivity
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hspan : R * mesh = 32 * N := by
    dsimp [R, mesh]
    field_simp
    ring
  have hmeshB : mesh * B = δ * N / 4 := by
    dsimp [mesh]
    field_simp
  have hcover : S ⊆ grid.biUnion bad := by
    intro n hn
    obtain ⟨w, hw0, hwN, hwlarge⟩ := hlarge n hn
    let j := ⌊w / mesh⌋₊
    have hj : j ∈ grid := by
      apply mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.floor_mono ((div_le_iff₀ hmesh).mpr (hspan ▸ hwN)))
    have hjw : (j : ℝ) * mesh ≤ w :=
      (le_div_iff₀ hmesh).mp (Nat.floor_le (div_nonneg hw0 hmesh.le))
    have hwj : w < ((j : ℝ) + 1) * mesh :=
      (div_lt_iff₀ hmesh).mp (Nat.lt_floor_add_one (w / mesh))
    have hdiff : |F n w - F n ((j : ℝ) * mesh)| ≤ δ * N / 2 := by
      calc
        _ ≤ (w - (j : ℝ) * mesh + 1) * B :=
          hinc n hn _ _ (mul_nonneg (Nat.cast_nonneg _) hmesh.le) hjw hwN
        _ ≤ (mesh + 1) * B :=
          mul_le_mul_of_nonneg_right (by rw [add_mul, one_mul] at hwj; linarith) hBpos.le
        _ ≤ _ := by rw [add_mul, one_mul, hmeshB]; linarith
    have htriangle : |F n w| ≤ |F n w - F n ((j : ℝ) * mesh)| + |F n ((j : ℝ) * mesh)| := by
      simpa only [sub_add_cancel] using abs_add_le (F n w - F n ((j : ℝ) * mesh))
        (F n ((j : ℝ) * mesh))
    exact mem_biUnion.mpr ⟨j, hj, mem_filter.mpr ⟨hn, by linarith⟩⟩
  have hcount : (grid.card : ℝ) ≤ 129 * B / δ := by
    have hratio : 1 ≤ B / δ := (le_div_iff₀ hd).mpr (by simpa using hd1.trans hB)
    simp only [grid, card_range, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ R + 1 := add_le_add_left (Nat.floor_le hR) _
      _ ≤ R + B / δ := add_le_add_right hratio _
      _ = _ := by dsimp [R]; rw [← add_div]; ring
  have hK : 0 ≤ K := (Nat.cast_nonneg _).trans (hfixed 0 le_rfl (by positivity))
  calc
    (S.card : ℝ) ≤ ∑ j ∈ grid, ((bad j).card : ℝ) := by
      exact_mod_cast (card_le_card hcover).trans (card_biUnion_le (s := grid) (t := bad))
    _ ≤ ∑ _j ∈ grid, K := by
      apply sum_le_sum
      intro j hj
      have hjR : (j : ℝ) ≤ R :=
        (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hj))).trans (Nat.floor_le hR)
      apply hfixed _ (mul_nonneg (Nat.cast_nonneg _) hmesh.le)
      rw [← hspan]
      exact mul_le_mul_of_nonneg_right hjR hmesh.le
    _ = (grid.card : ℝ) * K := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (129 * B / δ) * K := mul_le_mul_of_nonneg_right hcount hK

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.cutoff_grid' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.cutoff_grid
