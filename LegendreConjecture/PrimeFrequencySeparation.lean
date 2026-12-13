module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Data.Nat.Factorization.Basic

public section

namespace LegendreConjecture

open scoped BigOperators

private theorem factorization_prime_product {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (g : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ P, p ^ g p).factorization q = if q ∈ P then g q else 0 := by
  rw [Nat.factorization_prod_apply (fun p hp ↦ pow_ne_zero _ (hP p hp).ne_zero)]
  calc
    _ = ∑ p ∈ P, if p = q then g p else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Nat.Prime.factorization_pow (hP p hp), Finsupp.single_apply]
    _ = _ := Finset.sum_ite_eq' _ _ _

private theorem cross_products_ne {P : Finset ℕ} {D : ℕ} {e f : ℕ → ℕ}
    (r : ℕ → ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Odd p) (hr : ∀ p ∈ P, 0 < r p)
    (hD : 0 < D) (hDodd : Odd D)
    (hne : ∃ p ∈ P, e p ≠ f p) :
    D ^ (∑ p ∈ P, f p) * (∏ p ∈ P, (2 * p ^ r p) ^ e p) ≠
      D ^ (∑ p ∈ P, e p) * (∏ p ∈ P, (2 * p ^ r p) ^ f p) := by
  let total (g : ℕ → ℕ) := ∑ p ∈ P, g p
  let product (g : ℕ → ℕ) := ∏ p ∈ P, (2 * p ^ r p) ^ g p
  have hprime (p : ℕ) (hp : p ∈ P) : p.Prime := (hP p hp).1
  have htwo : 2 ∉ P := fun hp ↦ (hP 2 hp).2.not_two_dvd_nat dvd_rfl
  have product_ne_zero (g : ℕ → ℕ) : product g ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦
      pow_ne_zero _ (Nat.mul_ne_zero (by decide) (pow_ne_zero _ (hprime p hp).ne_zero))
  have product_factorization (g : ℕ → ℕ) (q : ℕ) :
      (product g).factorization q =
        total g * (2 : ℕ).factorization q + (if q ∈ P then r q * g q else 0) := by
    have hpowers : (∏ p ∈ P, p ^ (r p * g p)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (hprime p hp).ne_zero
    rw [show product g = 2 ^ total g * ∏ p ∈ P, p ^ (r p * g p) by
      simp only [product, total, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        pow_mul],
      Nat.factorization_mul (pow_ne_zero _ (by decide)) hpowers, Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, factorization_prime_product hprime]
  intro heq
  change D ^ total f * product e = D ^ total e * product f at heq
  have cross_factorization (g j : ℕ → ℕ) :
      (D ^ total j * product g).factorization 2 = total g := by
    rw [Nat.factorization_mul (pow_ne_zero _ hD.ne') (product_ne_zero g), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      Nat.factorization_eq_zero_of_not_dvd hDodd.not_two_dvd_nat, product_factorization]
    simp [htwo, Nat.prime_two.factorization_self]
  have htotal : total e = total f := by
    simpa only [cross_factorization] using congrArg (fun n : ℕ ↦ n.factorization 2) heq
  rw [← htotal] at heq
  have hproduct : product e = product f :=
    Nat.eq_of_mul_eq_mul_left (pow_pos hD _) heq
  obtain ⟨p, hp, hdiff⟩ := hne
  have hp2 : (2 : ℕ) ≠ p := fun h ↦ htwo (h.symm ▸ hp)
  apply hdiff
  apply Nat.eq_of_mul_eq_mul_left (hr p hp)
  simpa only [product_factorization, ite_eq_left hp, Nat.prime_two.factorization,
    Finsupp.single_apply, ite_eq_right hp2, mul_zero, zero_add] using
    congrArg (fun n : ℕ ↦ n.factorization p) hproduct

private theorem log_gap {a b : ℕ} {M : ℝ} (ha : 0 < a) (hab : a < b)
    (hbM : (b : ℝ) ≤ M) : 1 / M ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b : ℝ) := by exact_mod_cast ha.trans hab
  have hgap : (1 : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
    rw [le_sub_iff_add_le, add_comm]
    exact_mod_cast hab
  calc
    1 / M ≤ 1 / (b : ℝ) := one_div_le_one_div_of_le hb' hbM
    _ ≤ ((b : ℝ) - (a : ℝ)) / (b : ℝ) := div_le_div_of_nonneg_right hgap hb'.le
    _ = 1 - (a : ℝ) / (b : ℝ) := by rw [sub_div, div_self hb'.ne']
    _ ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos ha' hb')
      rw [Real.log_div ha'.ne' hb'.ne'] at hlog
      linarith

/-- Distinct bounded exponent vectors have separated logarithmic frequencies for powers of
distinct odd primes. -/
theorem prime_power_frequency_separation {P : Finset ℕ} {D B k : ℕ} {e f : ℕ → ℕ}
    (r : ℕ → ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Odd p) (hr : ∀ p ∈ P, 0 < r p)
    (hD : 0 < D) (hDodd : Odd D)
    (hB : 1 ≤ B) (hDB : D ≤ B) (hpB : ∀ p ∈ P, 2 * p ^ r p ≤ B)
    (he : ∑ p ∈ P, e p ≤ k) (hf : ∑ p ∈ P, f p ≤ k)
    (hne : ∃ p ∈ P, e p ≠ f p) :
    1 / (B : ℝ) ^ (2 * k) ≤
      |(∑ p ∈ P, (e p : ℝ) * Real.log (2 * (p : ℝ) ^ r p / (D : ℝ))) -
        ∑ p ∈ P, (f p : ℝ) * Real.log (2 * (p : ℝ) ^ r p / (D : ℝ))| := by
  let total (g : ℕ → ℕ) := ∑ p ∈ P, g p
  let product (g : ℕ → ℕ) := ∏ p ∈ P, (2 * p ^ r p) ^ g p
  let cross (g j : ℕ → ℕ) := D ^ total j * product g
  have hbase (p : ℕ) (hp : p ∈ P) : 0 < 2 * p ^ r p :=
    Nat.mul_pos (by decide) (pow_pos (hP p hp).1.pos _)
  have product_pos (g : ℕ → ℕ) : 0 < product g :=
    Finset.prod_pos fun p hp ↦ pow_pos (hbase p hp) _
  have cross_pos (g j : ℕ → ℕ) : 0 < cross g j :=
    Nat.mul_pos (pow_pos hD _) (product_pos g)
  have cross_le (g j : ℕ → ℕ) (hg : total g ≤ k) (hj : total j ≤ k) :
      (cross g j : ℝ) ≤ (B : ℝ) ^ (2 * k) := by
    exact_mod_cast (calc
      cross g j ≤ B ^ total j * B ^ total g := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_left hDB _)
        rw [← Finset.prod_pow_eq_pow_sum P g B]
        exact Finset.prod_le_prod fun p hp ↦ Nat.pow_le_pow_left (hpB p hp) _
      _ = B ^ (total j + total g) := (pow_add _ _ _).symm
      _ ≤ B ^ (2 * k) := pow_le_pow_right' hB (by omega))
  have hD' : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have log_product (g : ℕ → ℕ) : Real.log (product g : ℝ) =
      ∑ p ∈ P, (g p : ℝ) * Real.log (2 * (p : ℝ) ^ r p) := by
    have hfactor (p : ℕ) (hp : p ∈ P) : (2 * (p : ℝ) ^ r p) ^ g p ≠ 0 := by
      exact_mod_cast (pow_pos (hbase p hp) (g p)).ne'
    simp only [product, Nat.cast_prod, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
      Real.log_prod hfactor, Real.log_pow]
  have log_cross (g j : ℕ → ℕ) : Real.log (cross g j : ℝ) =
      (total j : ℝ) * Real.log (D : ℝ) + Real.log (product g : ℝ) := by
    have hg : (product g : ℝ) ≠ 0 := by exact_mod_cast (product_pos g).ne'
    simp only [cross, Nat.cast_mul, Nat.cast_pow, Real.log_mul (pow_ne_zero _ hD') hg,
      Real.log_pow]
  have log_sum (g : ℕ → ℕ) :
      (∑ p ∈ P, (g p : ℝ) * Real.log (2 * (p : ℝ) ^ r p / (D : ℝ))) =
        Real.log (product g : ℝ) - (total g : ℝ) * Real.log (D : ℝ) := by
    unfold total
    rw [log_product, Nat.cast_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' : (2 * (p : ℝ) ^ r p) ≠ 0 := by exact_mod_cast (hbase p hp).ne'
    rw [Real.log_div hp' hD', mul_sub]
  have hlog :
      (∑ p ∈ P, (e p : ℝ) * Real.log (2 * (p : ℝ) ^ r p / (D : ℝ))) -
        (∑ p ∈ P, (f p : ℝ) * Real.log (2 * (p : ℝ) ^ r p / (D : ℝ))) =
      Real.log (cross e f : ℝ) - Real.log (cross f e : ℝ) := by
    rw [log_sum, log_sum, log_cross, log_cross]
    abel
  rw [hlog]
  have hne' : cross e f ≠ cross f e := cross_products_ne r hP hr hD hDodd hne
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · rw [abs_sub_comm]
    exact (log_gap (cross_pos e f) hlt (cross_le f e hf he)).trans (le_abs_self _)
  · exact (log_gap (cross_pos f e) hgt (cross_le e f he hf)).trans (le_abs_self _)

end LegendreConjecture

/-- info: 'LegendreConjecture.prime_power_frequency_separation' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.prime_power_frequency_separation
