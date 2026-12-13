module

public import Mathlib.Data.Nat.Init

/-! # Exponent bounds for the moving radical estimate -/

public section

namespace LegendreConjecture.RowGeometry

/-- An upper bound for the auxiliary factor leaves a seventh power of `N`
after cancellation and extraction of the `D`-th power. -/
theorem radical_exponents {N B M R D d G : ℕ} (hN : 1 ≤ N) (hB : 2 ≤ B)
    (hd : 2 ≤ d) (hdD : d ≤ D) (hg : G ≤ B ^ (D + 3) * N ^ (d - 2))
    (h : (N ^ d) ^ (4 * D - 1) ≤ M * R ^ (4 * D) * G ^ (4 * D)) :
    N ^ 7 ≤ B ^ (M + 4 * (D + 3)) * R ^ 4 := by
  have hexp : 7 * D + (d - 2) * (4 * D) ≤ d * (4 * D - 1) := by
    rw [Nat.mul_sub, Nat.sub_mul, Nat.mul_one]
    have hmul := Nat.mul_le_mul_right (4 * D) hd
    omega
  have hM : M ≤ (B ^ M) ^ D := calc
    M ≤ 2 ^ M := Nat.le_of_lt Nat.lt_two_pow_self
    _ ≤ B ^ M := Nat.pow_le_pow_left hB M
    _ = (B ^ M) ^ 1 := (Nat.pow_one _).symm
    _ ≤ (B ^ M) ^ D := Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (by omega)
  apply (Nat.pow_le_pow_iff_left (by omega : D ≠ 0)).mp
  apply Nat.le_of_mul_le_mul_right (c := N ^ ((d - 2) * (4 * D)))
  · calc
      (N ^ 7) ^ D * N ^ ((d - 2) * (4 * D)) = N ^ (7 * D + (d - 2) * (4 * D)) := by
        rw [Nat.pow_add, Nat.pow_mul N 7 D]
      _ ≤ N ^ (d * (4 * D - 1)) := Nat.pow_le_pow_right hN hexp
      _ = (N ^ d) ^ (4 * D - 1) := Nat.pow_mul _ _ _
      _ ≤ M * R ^ (4 * D) * G ^ (4 * D) := h
      _ ≤ (B ^ M) ^ D * R ^ (4 * D) * (B ^ (D + 3) * N ^ (d - 2)) ^ (4 * D) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hM) (Nat.pow_le_pow_left hg _)
      _ = (B ^ (M + 4 * (D + 3)) * R ^ 4) ^ D * N ^ ((d - 2) * (4 * D)) := by
        rw [Nat.mul_pow (B ^ (D + 3)), Nat.mul_pow (B ^ (M + 4 * (D + 3))),
          Nat.pow_add B M, Nat.mul_pow (B ^ M), ← Nat.pow_mul B (D + 3),
          ← Nat.pow_mul N (d - 2), ← Nat.pow_mul B (4 * (D + 3)), ← Nat.pow_mul R 4,
          ← Nat.mul_assoc (D + 3) 4 D, Nat.mul_comm (D + 3) 4]
        ac_rfl
  · exact Nat.pow_pos hN

end LegendreConjecture.RowGeometry

/-- info: 'LegendreConjecture.RowGeometry.radical_exponents' depends on axioms:
    [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.RowGeometry.radical_exponents
