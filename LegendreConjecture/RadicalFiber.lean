module

public import LegendreConjecture.IntervalUpperSieve
public import Mathlib.Data.Nat.Totient

/-!
# A reciprocal-sum bound for a prime-factor fiber
-/

public section

namespace LegendreConjecture

open Finset

/-- The reciprocal sum over multiples of `k` with the same prime factors as `k`
is at most the reciprocal of `k.totient`. -/
theorem totient_fiber_le_one (S : Finset ℕ) {k : ℕ} (hk : 0 < k)
    (h : ∀ m ∈ S, 0 < m ∧ m.primeFactors = k.primeFactors) (hd : ∀ m ∈ S, k ∣ m) :
    (k.totient : ℝ) * (∑ m ∈ S, 1 / (m : ℝ)) ≤ 1 := by
  let K := ∏ m ∈ S, m
  have hK : 0 < K := prod_pos fun m hm ↦ (h m hm).1
  have hmK (m : ℕ) (hm : m ∈ S) : m ∣ K := dvd_prod_of_mem id hm
  have hKf : K.primeFactors ⊆ k.primeFactors := by
    intro p hp
    obtain ⟨hpp, hpK, _⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨m, hm, hpm⟩ := (hpp.prime.dvd_finsetProd_iff id).mp hpK
    rw [← (h m hm).2]
    exact hpp.mem_primeFactors hpm (h m hm).1.ne'
  let d (m : ℕ) := k * (K / m)
  have hdK (m : ℕ) (hm : m ∈ S) : d m ∣ K := by
    refine ⟨m / k, ?_⟩
    change K = k * (K / m) * (m / k)
    rw [mul_right_comm, Nat.mul_div_cancel' (hd m hm), Nat.mul_div_cancel' (hmK m hm)]
  have htot (m : ℕ) (hm : m ∈ S) : (d m).totient = k.totient * (K / m) := by
    have hdm : (d m).primeFactors = k.primeFactors :=
      ((Nat.primeFactors_mono (hdK m hm) hK.ne').trans hKf).antisymm
        (Nat.primeFactors_mono (dvd_mul_right k (K / m))
          (Nat.pos_of_dvd_of_pos (hdK m hm) hK).ne')
    apply Nat.eq_of_mul_eq_mul_right
      (prod_pos fun p hp ↦ Nat.pos_of_mem_primeFactors (n := k) hp)
    calc
      (d m).totient * (∏ p ∈ k.primeFactors, p) =
          d m * (∏ p ∈ k.primeFactors, (p - 1)) := by
        simpa only [hdm] using Nat.totient_mul_prod_primeFactors (d m)
      _ = (k.totient * (K / m)) * (∏ p ∈ k.primeFactors, p) := by
        dsimp only [d]
        rw [mul_right_comm k, ← Nat.totient_mul_prod_primeFactors, mul_right_comm k.totient]
  have hinj : Set.InjOn d S := by
    intro m hm n hn heq
    have hquot : K / m = K / n := Nat.eq_of_mul_eq_mul_left hk heq
    rw [← Nat.div_div_self (hmK m hm) hK.ne', hquot, Nat.div_div_self (hmK n hn) hK.ne']
  have hsum : (∑ m ∈ S, (d m).totient) ≤ K := by
    rw [← Nat.sum_totient K]
    refine sum_le_sum_of_injOn d hinj ?_ (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ Nat.zero_le _)
    intro j hj
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hj
    exact Nat.mem_divisors.mpr ⟨hdK m hm, hK.ne'⟩
  have hsumR : (∑ m ∈ S, ((d m).totient : ℝ)) ≤ (K : ℝ) := by exact_mod_cast hsum
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  refine le_of_mul_le_mul_right ?_ hKR
  rw [one_mul, mul_assoc, sum_mul, mul_sum]
  refine le_trans (le_of_eq (sum_congr rfl ?_)) hsumR
  intro m hm
  rw [htot m hm, Nat.cast_mul, Nat.cast_div_charZero (hmK m hm), div_mul_eq_mul_div₀, one_mul]

end LegendreConjecture

/-- info: 'LegendreConjecture.totient_fiber_le_one' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.totient_fiber_le_one
