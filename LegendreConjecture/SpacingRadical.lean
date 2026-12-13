module

public import LegendreConjecture.AbcSpecialization
import LegendreConjecture.SpacingGap
import LegendreConjecture.RadicalExponents
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A moving radical bound uniform over bounded reduced spacing ratios. -/

public section

namespace LegendreConjecture.RowGeometry

/-- The offset and common scale may grow with the anchor. Only the sum of the
two reduced gaps is bounded by the fixed parameter D. -/
theorem spacing_radical_bound (h : ClassicalAbc) (D : ℕ) :
    ∃ C : ℕ, ∀ N K a p q r : ℕ, 1 ≤ N → 3 ≤ K → 0 < p → 0 < q → 0 < r →
      p + q ≤ D → a + (p + q) * r ≤ K →
      N ^ 7 ≤ (K + 1) ^ C *
        ((N + a) * (N + a + p * r) * (N + a + (p + q) * r)).primeFactors.prod id ^ 4 := by
  by_cases hD : 2 ≤ D
  swap
  · exact ⟨0, fun N K a p q r _ _ hp hq _ hd _ ↦ False.elim (by omega)⟩
  obtain ⟨M, hM⟩ := abc_integer_bound h (4 * D - 1) (by omega)
  refine ⟨M + 4 * (D + 3), ?_⟩
  intro N K a p q r hN hK hp hq hr hdD hk
  let B := K + 1
  let d := p + q
  let x := N + a
  let y := x + p * r
  let z := x + d * r
  let R := UniqueFactorizationMonoid.radical (x * y * z)
  have hd : 2 ≤ d := by unfold d; omega
  have hx : 0 < x := by unfold x; omega
  have hy : 0 < y := by unfold y; omega
  have hz : 0 < z := by unfold z; omega
  have hNy : N ≤ y := by unfold y x; omega
  have hB : 2 ≤ B := by unfold B; omega
  have hdB : d ≤ B := by
    have := Nat.le_mul_of_pos_right d hr
    unfold d B at *
    omega
  have hrB : r ≤ B := by
    have := Nat.le_mul_of_pos_left r (by omega : 0 < d)
    unfold d B at *
    omega
  have hzB : z ≤ B * y := by
    calc
      z ≤ K + N := by unfold z d x; omega
      _ ≤ K * y + y := Nat.add_le_add (Nat.le_mul_of_pos_right K hy) hNy
      _ = _ := by unfold B; ring
  obtain ⟨hlt, hgap⟩ := spacing_gap hx hp hq hr
  let G := Nat.dist (y ^ d) (x ^ q * z ^ p)
  have hg : G ≤ B ^ (D + 3) * y ^ (d - 2) := by
    have hpB : p ≤ B := le_trans (Nat.le_add_right _ _) hdB
    have hqB : q ≤ B := le_trans (Nat.le_add_left _ _) hdB
    calc
      G ≤ p * q * d * r ^ 2 * z ^ (d - 2) := hgap
      _ ≤ B * B * B * B ^ 2 * (B * y) ^ (d - 2) := by gcongr
      _ = B ^ (5 + (d - 2)) * y ^ (d - 2) := by rw [mul_pow, pow_add]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by unfold d; omega))
  have hsupport : (y ^ d * (x ^ q * z ^ p)).primeFactors ⊆ R.primeFactors := by
    unfold R
    rw [Nat.primeFactors_radical, Nat.primeFactors_mul (by positivity) (by positivity),
      Nat.primeFactors_mul (pow_ne_zero q hx.ne') (pow_ne_zero p hz.ne'),
      Nat.primeFactors_pow _ (by omega : d ≠ 0), Nat.primeFactors_pow _ hq.ne',
      Nat.primeFactors_pow _ hp.ne', Nat.primeFactors_mul (Nat.mul_pos hx hy).ne' hz.ne',
      Nat.primeFactors_mul hx.ne' hy.ne']
    intro i hi
    simp only [Finset.mem_union] at hi ⊢
    exact hi.elim (fun h ↦ Or.inl (Or.inr h)) (Or.imp_left Or.inl)
  have hraw := abc_max_pow_le (k := 4 * D - 1) (K := M)
    (fun a b c ha hb _ hab _ _ he ↦ hM a b c ha hb he hab)
    (pow_pos hy d) (Nat.mul_pos (pow_pos hx q) (pow_pos hz p)) hlt.ne'
    (Nat.radical_pos _) hsupport
  rw [show 4 * D - 1 + 1 = 4 * D by omega, max_eq_left hlt.le] at hraw
  rw [primeFactors_prod_eq_radical]
  exact (Nat.pow_le_pow_left hNy 7).trans (radical_exponents hy hB hd hdD hg hraw)

end LegendreConjecture.RowGeometry

/-- info: 'LegendreConjecture.RowGeometry.spacing_radical_bound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.RowGeometry.spacing_radical_bound
