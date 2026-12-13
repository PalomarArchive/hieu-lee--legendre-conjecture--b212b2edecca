module

public import LegendreConjecture.RowGeometry
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Moving radical bounds for failed rows

Four failed overlaps give three distinct square multiples in one short interval.
A uniform radical lower bound for three distinct shifts then bounds the index of
the original square in terms of the strip's quotient bound.
-/

public section

namespace LegendreConjecture.RowGeometry

open scoped BigOperators

/-- The moving binary forms input for `Y ∏ i, (X + d i * Y)` at `Y = 1` and
`ε = 1/4`, with `C` measuring the loss in the shift bound. -/
@[expose] def MovingRadicalHypothesis (C : ℕ) : Prop :=
  ∀ (N K : ℕ) (d : Fin 3 → ℕ), 1 ≤ N → 3 ≤ K → Function.Injective d →
    (∀ i, d i ≤ K) →
    N ^ 7 ≤ (K + 1) ^ C * (∏ i, (N + d i)).primeFactors.prod id ^ 4

/-- The radical of three positive square multiples has a fourth-power upper bound
in terms of their common multiplier cap and their common value cap. -/
theorem square_multiples_radical_fourth_le {S M : ℕ} (a x : Fin 3 → ℕ)
    (ha : ∀ i, 1 ≤ a i) (hx : ∀ i, 0 < x i) (haS : ∀ i, a i ≤ S)
    (hM : ∀ i, a i * (x i) ^ 2 ≤ M) :
    (∏ i, a i * (x i) ^ 2).primeFactors.prod id ^ 4 ≤ S ^ 6 * M ^ 6 := by
  let P := ∏ i, a i * x i
  have hP : 0 < P := Finset.prod_pos fun i _ ↦ Nat.mul_pos (ha i) (hx i)
  have hdvd : (∏ i, a i * (x i) ^ 2) ∣ P ^ 2 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ ⟨a i, by ring⟩
  have hsupport : (∏ i, a i * (x i) ^ 2).primeFactors ⊆ P.primeFactors := by
    rw [← Nat.primeFactors_pow P (by decide : (2 : ℕ) ≠ 0)]
    exact Nat.primeFactors_mono hdvd (pow_ne_zero 2 hP.ne')
  have hrad : (∏ i, a i * (x i) ^ 2).primeFactors.prod id ∣ P :=
    (Finset.prod_dvd_prod_of_subset _ _ id hsupport).trans (Nat.prod_primeFactors_dvd P)
  have hsquare : P ^ 2 ≤ (S * M) ^ 3 := by
    rw [← Finset.prod_pow, ← show (∏ _ : Fin 3, S * M) = (S * M) ^ 3 by simp]
    exact Finset.prod_le_prod fun i _ ↦ calc
      (a i * x i) ^ 2 = a i * (a i * (x i) ^ 2) := by ring
      _ ≤ S * M := Nat.mul_le_mul (haS i) (hM i)
  calc
    (∏ i, a i * (x i) ^ 2).primeFactors.prod id ^ 4 ≤ P ^ 4 :=
      Nat.pow_le_pow_left (Nat.le_of_dvd hP hrad) 4
    _ = (P ^ 2) ^ 2 := by ring
    _ ≤ ((S * M) ^ 3) ^ 2 := Nat.pow_le_pow_left hsquare 2
    _ = S ^ 6 * M ^ 6 := by ring

/-- Under the moving radical hypothesis, four failed rows bound the square index
in terms of the strip's quotient bound. -/
theorem square_index_le_of_four_failed_rows {C n T : ℕ}
    (hMoving : MovingRadicalHypothesis C) (hT : T < n)
    (hcount : 4 ≤ (failedRows n T).card) :
    let S := T ^ 2 / (n - T)
    n ≤ (S + 4) ^ (8 * (C + 6) + 6) := by
  intro S
  obtain ⟨N, K, hnN, hK, hKcap, a, x, hax, hdistinct⟩ :=
    four_failed_rows_force_three_square_multiples hT hcount
  have hN : 1 ≤ N := by omega
  let z (i : Fin 3) := a i * (x i) ^ 2
  let d (i : Fin 3) := z i - N
  have hshift (i : Fin 3) : N + d i = z i := Nat.add_sub_of_le (hax i).2.2.2.1
  have hd : Function.Injective d := by
    intro i j hij
    apply hdistinct
    change z i = z j
    rw [← hshift i, ← hshift j, hij]
  have hdK (i : Fin 3) : d i ≤ K := by
    have hi : z i ≤ N + K := (hax i).2.2.2.2
    dsimp [d]
    omega
  have hlower := hMoving N K d hN hK hd hdK
  simp only [hshift] at hlower
  have hrad := square_multiples_radical_fourth_le a x
    (fun i ↦ (hax i).1) (fun i ↦ (hax i).2.2.1)
    (fun i ↦ (hax i).2.1) (fun i ↦ (hax i).2.2.2.2)
  have hwidth : N + K ≤ N * (K + 1) := calc
    N + K ≤ N + N * K := Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right K hN) N
    _ = N * (K + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  have hcancel : N ≤ S ^ 6 * (K + 1) ^ (C + 6) := by
    apply le_of_mul_le_mul_right _ (show 0 < N ^ 6 by positivity)
    calc
      N * N ^ 6 = N ^ 7 := by ring
      _ ≤ (K + 1) ^ C * (∏ i, z i).primeFactors.prod id ^ 4 := hlower
      _ ≤ (K + 1) ^ C * (S ^ 6 * (N + K) ^ 6) := Nat.mul_le_mul_left _ hrad
      _ ≤ (K + 1) ^ C * (S ^ 6 * (N * (K + 1)) ^ 6) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hwidth 6))
      _ = S ^ 6 * (K + 1) ^ (C + 6) * N ^ 6 := by rw [mul_pow, pow_add]; ring
  have hbase : K + 1 ≤ (S + 4) ^ 8 := calc
    K + 1 ≤ (S + 4) ^ 7 + 1 := Nat.add_le_add_right hKcap 1
    _ ≤ (S + 4) ^ 7 + (S + 4) ^ 7 :=
      Nat.add_le_add_left (Nat.one_le_pow 7 _ (by positivity)) _
    _ = (S + 4) ^ 7 * 2 := by rw [Nat.mul_two]
    _ ≤ (S + 4) ^ 7 * (S + 4) := Nat.mul_le_mul_left _ (by
      exact (by decide : 2 ≤ 4).trans (Nat.le_add_left 4 S))
    _ = (S + 4) ^ 8 := (pow_succ (S + 4) 7).symm
  calc
    n ≤ N := hnN
    _ ≤ S ^ 6 * (K + 1) ^ (C + 6) := hcancel
    _ ≤ (S + 4) ^ 6 * ((S + 4) ^ 8) ^ (C + 6) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right S 4) 6)
        (Nat.pow_le_pow_left hbase (C + 6))
    _ = (S + 4) ^ (8 * (C + 6) + 6) := by rw [← pow_mul, ← pow_add]; congr 1; omega

/-- Under the moving radical hypothesis, above the explicit threshold there are
at most three failed rows in the strip. -/
theorem failed_rows_card_le_three_of_moving_radical {C n T : ℕ}
    (hMoving : MovingRadicalHypothesis C) (hT : T < n)
    (hlarge : (T ^ 2 / (n - T) + 4) ^ (8 * (C + 6) + 6) < n) :
    (failedRows n T).card ≤ 3 := by
  by_contra! hcount
  exact (not_le_of_gt hlarge) (square_index_le_of_four_failed_rows hMoving hT hcount)

end LegendreConjecture.RowGeometry

/-- info: 'LegendreConjecture.RowGeometry.square_multiples_radical_fourth_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.RowGeometry.square_multiples_radical_fourth_le

/-- info: 'LegendreConjecture.RowGeometry.square_index_le_of_four_failed_rows' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.RowGeometry.square_index_le_of_four_failed_rows

/-- info: 'LegendreConjecture.RowGeometry.failed_rows_card_le_three_of_moving_radical' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.RowGeometry.failed_rows_card_le_three_of_moving_radical
