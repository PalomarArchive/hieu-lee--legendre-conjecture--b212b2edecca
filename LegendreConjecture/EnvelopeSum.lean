module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A kernel-checked rational upper sum for the negative lobes from radius 1 to 8.
Each cell is rounded up independently to a multiple of 10⁻⁷. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Finset

private def distIndex (j : ℕ) := min (j % 2048) (2047 - j % 2048)

private def polynomial (d : ℕ) :=
  100 * 2048^4 - 164 * 2048^2 * d^2 + 82 * (d+1)^4

private def numerator (j : ℕ) :=
  let d := distIndex j
  (d+1) * 2048^2 * (polynomial d)^2 * 1000 * (if j < 1024 then 1 else d+1)

private def denominator (j : ℕ) :=
  (j+2048)^2 * (j+4096) * 2048^8 * (if j < 1024 then 1 else j)

private def bill (j : ℕ) : ℕ := numerator j / denominator j + 1

private def total : ℕ → ℕ
  | 0 => 0
  | j+1 => total j + bill j

set_option maxRecDepth 60000 in
private theorem total_le : total 14336 ≤ 623600000 := by decide +kernel

private theorem sum_bill (N : ℕ) : ∑ j ∈ range N, bill j = total N := by
  induction N with
  | zero => simp [total]
  | succ j ih => rw [sum_range_succ,ih,total]

theorem cell_sum : ∃ b : ℕ → ℝ, (∀ j, 0 ≤ b j) ∧
    (∑ j ∈ range 14336, b j) ≤ 1559 / 25 ∧ ∀ j : ℕ,
      let d := min (j % 2048) (2047 - j % 2048)
      let x := 1 + (j : ℝ) / 2048
      let l := (d : ℝ) / 2048
      let r := ((d : ℝ) + 1) / 2048
      let a := 1 - (164 / 100) * l^2 + (82 / 100) * r^4
      (if j < 1024 then r * a^2 / (x^2 * (x+1)) else r^2 * a^2 / (x^2 * (x^2-1))) ≤ b j := by
  refine ⟨fun j ↦ (bill j : ℝ) / 10000000, fun _ ↦ by positivity, ?_, ?_⟩
  · simp only [div_eq_mul_inv, ← sum_mul, ← Nat.cast_sum, sum_bill]
    have h : (total 14336 : ℝ) ≤ 623600000 := by exact_mod_cast total_le
    exact (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (10000000:ℝ)⁻¹)).trans (by norm_num)
  intro j
  let d := distIndex j
  have hd : d ≤ 1023 := by unfold d distIndex; omega
  have hsub : 164 * 2048^2 * d^2 ≤ (100 : ℕ) * 2048^4 := by
    have h := Nat.pow_le_pow_left hd 2
    omega
  have hden : 0 < denominator j := by
    unfold denominator
    split
    · positivity
    · have : 0 < j := by omega
      positivity
  have hw : (numerator j : ℝ) / denominator j / 10000000 ≤ (bill j : ℝ) / 10000000 := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    have h : numerator j < bill j * denominator j := Nat.lt_div_mul_add hden |>.trans_eq
      (by unfold bill; ring)
    exact_mod_cast h.le
  refine le_trans (le_of_eq ?_) hw
  have hp : (polynomial d : ℝ) =
      100 * 2048^4 - 164 * 2048^2 * (d : ℝ)^2 + 82 * ((d : ℝ)+1)^4 := by
    unfold polynomial
    rw [Nat.cast_add,Nat.cast_sub hsub]
    push_cast
    ring
  dsimp only [numerator,denominator]
  change (if j < 1024 then _ else _) = _
  by_cases hj : j < 1024
  · simp only [hj,ite_true, Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,
      Nat.cast_one,show distIndex j = d from rfl,hp]
    unfold d distIndex
    field_simp
    ring
  · have hj0 : 0 < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hf : (1 + (j : ℝ) / 2048)^2 - 1 = j * (j+4096) / (2048:ℝ)^2 := by ring
    simp only [hj,ite_false, Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,
      Nat.cast_one,show distIndex j = d from rfl,hp,hf]
    unfold d distIndex
    field_simp
    ring

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.cell_sum' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.cell_sum
