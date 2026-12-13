module

public import LegendreConjecture.Basic
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith

/-!
# Short-interval deviations and deletion of sparse square intervals

A weight is a function `a : ℕ → ℝ`. The model case is the von Mangoldt function.
`shortDev a x H` compares the weight on `x < m ≤ x + H` with the length `H`.

`deleteDyadic a` sets the weight to zero on every open square interval whose lower index is a
power of two. The barrier modules compare hypotheses on `a` with the same hypotheses on
`deleteDyadic a`. The deleted weight has no prime mass in infinitely many square intervals.
-/

@[expose] public section

namespace LegendreConjecture

open Finset

/-- The weight of `a` on the integers `x < m ≤ x + H`, minus the length `H`. -/
noncomputable def shortDev (a : ℕ → ℝ) (x H : ℕ) : ℝ :=
  ∑ m ∈ Ioc x (x + H), a m - H

/-- The weight carried by the primes strictly between `n²` and `(n + 1)²`. -/
noncomputable def primeMass (a : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ primesBetweenSquares n, a p

/-- `m` lies strictly between `(2 ^ k)²` and `(2 ^ k + 1)²` for some `k`. -/
def InDyadicSquare (m : ℕ) : Prop :=
  ∃ k : ℕ, m ∈ Set.Ioo ((2 ^ k) ^ 2) ((2 ^ k + 1) ^ 2)

open scoped Classical in
/-- The weight with every square interval of power-of-two index removed. -/
noncomputable def deleteDyadic (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  if InDyadicSquare m then 0 else a m

theorem shortDev_vonMangoldt (x H : ℕ) :
    shortDev ArithmeticFunction.vonMangoldt x H =
      Chebyshev.psi (x + H : ℕ) - Chebyshev.psi (x : ℕ) - H := by
  simp only [shortDev, Chebyshev.psi, Nat.floor_natCast]
  rw [← sum_Ioc_consecutive _ (Nat.zero_le x) (Nat.le_add_right x H)]
  ring

theorem deleteDyadic_of_not {a : ℕ → ℝ} {m : ℕ} (h : ¬ InDyadicSquare m) :
    deleteDyadic a m = a m := by
  simp [deleteDyadic, h]

theorem deleteDyadic_of_mem {a : ℕ → ℝ} {m : ℕ} (h : InDyadicSquare m) :
    deleteDyadic a m = 0 := by
  simp [deleteDyadic, h]

theorem deleteDyadic_nonneg {a : ℕ → ℝ} (ha : 0 ≤ a) : 0 ≤ deleteDyadic a := by
  intro m
  unfold deleteDyadic
  split_ifs
  · exact le_rfl
  · exact ha m

theorem deleteDyadic_le {a : ℕ → ℝ} (ha : 0 ≤ a) : deleteDyadic a ≤ a := by
  intro m
  unfold deleteDyadic
  split_ifs
  · exact ha m
  · exact le_rfl

/-- The deleted weight carries no prime mass in any square interval of power-of-two index. -/
theorem primeMass_deleteDyadic (a : ℕ → ℝ) (k : ℕ) :
    primeMass (deleteDyadic a) (2 ^ k) = 0 := by
  refine sum_eq_zero fun p hp ↦ deleteDyadic_of_mem ⟨k, (mem_primesBetweenSquares.mp hp).1⟩

/-- Infinitely many square intervals carry no prime mass of the deleted weight. -/
theorem frequently_primeMass_deleteDyadic_eq_zero (a : ℕ → ℝ) :
    ∃ᶠ n : ℕ in Filter.atTop, primeMass (deleteDyadic a) n = 0 := by
  refine Filter.frequently_atTop.mpr fun N ↦ ⟨2 ^ N, ?_, primeMass_deleteDyadic a N⟩
  exact (Nat.lt_two_pow_self).le

end LegendreConjecture

/-- info: 'LegendreConjecture.frequently_primeMass_deleteDyadic_eq_zero' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.frequently_primeMass_deleteDyadic_eq_zero
