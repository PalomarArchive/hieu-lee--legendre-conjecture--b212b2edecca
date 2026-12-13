module

public import LegendreConjecture.IntegerSampling
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.Log
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! The finite cancellation identity for locally sieved integer samples. -/

@[expose] public section

namespace LegendreConjecture.IntegerSampling

open ArithmeticFunction

/-- The other samples at distance at most `R` from `m`. -/
def sieveNeighbors (S : Finset ℕ) (m R : ℕ) : Finset ℕ :=
  S.filter (fun k ↦ k ≠ m ∧ Nat.dist k m ≤ R)

/-- The primes used by the local sieve. -/
def sievePrimes (R : ℕ) : Finset ℕ :=
  (Finset.range (R + 1)).filter Nat.Prime

/-- Nearby samples with no divisor among the sieve primes. -/
def sieveSurvivors (S : Finset ℕ) (m R : ℕ) : Finset ℕ :=
  (sieveNeighbors S m R).filter (fun k ↦ ∀ p ∈ sievePrimes R, ¬ p ∣ k)

/-- Nearby samples that are positive powers of the sieve primes. -/
def sieveCorrections (S : Finset ℕ) (m R : ℕ) : Finset ℕ := by
  letI (k p : ℕ) : Decidable (∃ e ∈ Finset.Icc 1 (Nat.log 2 k), p ^ e = k) := inferInstance
  exact (sieveNeighbors S m R).filter (fun k ↦
    ∃ p ∈ sievePrimes R, ∃ e ∈ Finset.Icc 1 (Nat.log 2 k), p ^ e = k)

/-- The scaled logarithmic offset of `k` from the center `m`. -/
noncomputable def sieveOffset (m k : ℕ) : ℝ :=
  (m : ℝ) * Real.log ((k : ℝ) / m)

/-- The polynomial factor evaluated at the offset of `k`, with roots at the offsets
of `J` and their negatives. -/
noncomputable def sieveWeight (m : ℕ) (J : Finset ℕ) (k : ℕ) : ℝ :=
  ∏ j ∈ J, (1 - sieveOffset m k ^ 2 / sieveOffset m j ^ 2)

theorem sieveWeight_center {m : ℕ} (hm : 0 < m) (J : Finset ℕ) :
    sieveWeight m J m = 1 := by
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp [sieveWeight, sieveOffset, div_self hm']

theorem sieveWeight_eq_zero {m k : ℕ} {J : Finset ℕ} (hk : k ∈ J)
    (hv : sieveOffset m k ≠ 0) : sieveWeight m J k = 0 := by
  apply Finset.prod_eq_zero hk
  rw [div_self (pow_ne_zero 2 hv), sub_self]

/-- Subtracting the known small-prime powers leaves the center and the samples
farther than `R`. The prefactor can be any function normalized at the center. -/
theorem sum_sub_sieveCorrections {S : Finset ℕ} {m : ℕ} (hm : m ∈ S)
    (hpos : ∀ k ∈ S, 0 < k) (R : ℕ) {b : ℕ → ℝ} (hb : b m = 1) :
    let w := fun k ↦ vonMangoldt k * b k * sieveWeight m (sieveSurvivors S m R) k
    (∑ k ∈ S, w k) - (∑ k ∈ sieveCorrections S m R, w k) =
      vonMangoldt m + ∑ k ∈ S.filter (fun k ↦ R < Nat.dist k m), w k := by
  intro w
  have hcenter : w m = vonMangoldt m := by
    simp [w, hb, sieveWeight_center (hpos m hm)]
  have hsum : (∑ k ∈ sieveCorrections S m R, w k) = ∑ k ∈ sieveNeighbors S m R, w k := by
    refine Finset.sum_subset (show sieveCorrections S m R ⊆ sieveNeighbors S m R from
      Finset.filter_subset _ _) ?_
    intro k hk hA
    by_cases hΛ : vonMangoldt k = 0
    · simp [w, hΛ]
    by_cases hJ : k ∈ sieveSurvivors S m R
    · obtain ⟨hkS, hne, _⟩ := Finset.mem_filter.mp hk
      simp [w, sieveWeight_eq_zero hJ (mul_log_ne_zero (hpos m hm) (hpos k hkS) hne)]
    exfalso
    apply hA
    have hdiv : ¬ ∀ p ∈ sievePrimes R, ¬ p ∣ k :=
      fun h ↦ hJ (Finset.mem_filter.mpr ⟨hk, h⟩)
    simp only [not_forall, exists_prop, not_not] at hdiv
    obtain ⟨p, hp, hpk⟩ := hdiv
    obtain ⟨q, e, hq, he, rfl⟩ := (isPrimePow_nat_iff k).mp (vonMangoldt_ne_zero_iff.mp hΛ)
    have hpq := Nat.prime_eq_prime_of_dvd_pow (Finset.mem_filter.mp hp).2 hq hpk
    exact Finset.mem_filter.mpr ⟨hk, p, hp, e,
      Finset.mem_Icc.mpr ⟨he, Nat.le_log_of_pow_le (by decide) (Nat.pow_le_pow_left hq.two_le e)⟩,
      by rw [hpq]⟩
  have hnear : S.filter (fun k ↦ Nat.dist k m ≤ R) = insert m (sieveNeighbors S m R) := by
    ext k
    by_cases hkm : k = m
    · subst k
      simp [hm]
    · simp [sieveNeighbors, hkm]
  have hsplit : (∑ k ∈ S.filter (fun k ↦ Nat.dist k m ≤ R), w k) +
      (∑ k ∈ S.filter (fun k ↦ R < Nat.dist k m), w k) = ∑ k ∈ S, w k := by
    simpa only [not_le] using S.sum_filter_add_sum_filter_not (fun k ↦ Nat.dist k m ≤ R) w
  have hnot : m ∉ sieveNeighbors S m R := by simp [sieveNeighbors]
  rw [← hsplit, hnear, Finset.sum_insert hnot, hcenter, ← hsum]
  exact sub_eq_iff_eq_add.mpr (by ac_rfl)

end LegendreConjecture.IntegerSampling

/-- info: 'LegendreConjecture.IntegerSampling.sieveWeight_center' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.IntegerSampling.sieveWeight_center

/-- info: 'LegendreConjecture.IntegerSampling.sieveWeight_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.IntegerSampling.sieveWeight_eq_zero

/-- info: 'LegendreConjecture.IntegerSampling.sum_sub_sieveCorrections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.IntegerSampling.sum_sub_sieveCorrections
