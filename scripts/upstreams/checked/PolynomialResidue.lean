module

public import Mathlib

public section

namespace LegendreConjecture.Checked

open MvPolynomial

private theorem clearDenominators (P : MvPolynomial (Fin 3) ℚ) :
    ∃ (D : ℕ) (Q : MvPolynomial (Fin 3) ℤ), D ≠ 0 ∧
      map (Int.castRingHom ℚ) Q = C (D : ℚ) * P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c.den, C c.num, c.den_nz, ?_⟩
    have hden : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_nz
    have hnum : c * (c.den : ℚ) = (c.num : ℚ) :=
      (eq_div_iff hden).mp c.num_div_den.symm
    rw [map_C, ← map_mul, mul_comm (c.den : ℚ), hnum]
    simp only [Int.coe_castRingHom]
  | add P R hP hR =>
    obtain ⟨D, Q, hD, hQ⟩ := hP
    obtain ⟨E, S, hE, hS⟩ := hR
    refine ⟨D * E, C (E : ℤ) * Q + C (D : ℤ) * S, mul_ne_zero hD hE, ?_⟩
    simp only [map_add, map_mul, map_C, hQ, hS, Int.coe_castRingHom, Int.cast_natCast,
      Nat.cast_mul]
    ring
  | mul_X P i hP =>
    obtain ⟨D, Q, hD, hQ⟩ := hP
    exact ⟨D, Q * X i, hD, by rw [map_mul, map_X, hQ, mul_assoc]⟩

private theorem intEvalModEq (Q : MvPolynomial (Fin 3) ℤ) {x : ℤ} {a b : Fin 3 → ℤ}
    (h : ∀ i, a i ≡ b i [ZMOD x]) : eval a Q ≡ eval b Q [ZMOD x] := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    simp only [eval_C]
    exact Int.ModEq.refl c
  | add Q R hQ hR => simpa only [eval_add] using hQ.add hR
  | mul_X Q i hQ => simpa only [eval_mul, eval_X] using hQ.mul (h i)

private theorem intEvalBound (Q : MvPolynomial (Fin 3) ℤ) :
    ∃ C : ℕ, ∀ (K : ℕ) (b : Fin 3 → ℤ), 3 ≤ K →
      (∀ i, (b i).natAbs ≤ K ^ 3) → (eval b Q).natAbs ≤ (K + 1) ^ C := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c.natAbs, fun K b hK _ ↦ ?_⟩
    rw [eval_C]
    exact c.natAbs.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)
  | add Q R hQ hR =>
    obtain ⟨D, hD⟩ := hQ
    obtain ⟨E, hE⟩ := hR
    refine ⟨max D E + 1, fun K b hK hb ↦ ?_⟩
    rw [eval_add, pow_succ]
    have hbase : 0 < K + 1 := by omega
    calc
      (eval b Q + eval b R).natAbs ≤ (eval b Q).natAbs + (eval b R).natAbs :=
        Int.natAbs_add_le _ _
      _ ≤ (K + 1) ^ max D E + (K + 1) ^ max D E :=
        Nat.add_le_add ((hD K b hK hb).trans (Nat.pow_le_pow_right hbase (le_max_left _ _)))
          ((hE K b hK hb).trans (Nat.pow_le_pow_right hbase (le_max_right _ _)))
      _ = (K + 1) ^ max D E * 2 := by rw [mul_two]
      _ ≤ (K + 1) ^ max D E * (K + 1) := Nat.mul_le_mul_left _ (by omega)
  | mul_X Q i hQ =>
    obtain ⟨D, hD⟩ := hQ
    refine ⟨D + 3, fun K b hK hb ↦ ?_⟩
    rw [eval_mul, eval_X, Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul (hD K b hK hb) ((hb i).trans (Nat.pow_le_pow_left (by omega) _))

theorem polynomial_residue (P : MvPolynomial (Fin 3) ℚ) :
    ∃ C : ℕ, ∀ (x K : ℕ) (a b : Fin 3 → ℤ), 3 ≤ K →
      (∀ i, (x : ℤ) ∣ a i - b i) → (∀ i, (b i).natAbs ≤ K ^ 3) →
      MvPolynomial.eval (fun i ↦ (a i : ℚ)) P = 0 →
      MvPolynomial.eval (fun i ↦ (b i : ℚ)) P ≠ 0 → x ≤ (K + 1) ^ C := by
  obtain ⟨D, Q, hD, hQ⟩ := clearDenominators P
  obtain ⟨C, hC⟩ := intEvalBound Q
  refine ⟨C, fun x K a b hK hab hb ha₀ hb₀ ↦ ?_⟩
  have hEval (v : Fin 3 → ℤ) :
      (eval v Q : ℚ) = (D : ℚ) * eval (fun i ↦ (v i : ℚ)) P := by
    change Int.castRingHom ℚ (Q.eval₂ (RingHom.id ℤ) v) = _
    rw [hom_eval₂, RingHom.comp_id, eval₂_eq_eval_map, hQ, eval_mul, eval_C]
    simp only [Int.coe_castRingHom]
  have hQa : eval a Q = 0 := by
    have hzero : (eval a Q : ℚ) = 0 := by rw [hEval, ha₀, mul_zero]
    exact_mod_cast hzero
  have hQb : eval b Q ≠ 0 := by
    intro h
    have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
    exact (mul_ne_zero hDq hb₀) ((hEval b).symm.trans (by rw [h, Int.cast_zero]))
  have hmod : eval b Q ≡ eval a Q [ZMOD (x : ℤ)] :=
    intEvalModEq Q (fun i ↦ Int.modEq_iff_dvd.mpr (hab i))
  rw [hQa] at hmod
  have hdvd : (x : ℤ) ∣ eval b Q := Int.modEq_zero_iff_dvd.mp hmod
  exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hQb) (by
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hdvd)).trans (hC K b hK hb)

end LegendreConjecture.Checked

/-- info: 'LegendreConjecture.Checked.polynomial_residue' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.polynomial_residue
