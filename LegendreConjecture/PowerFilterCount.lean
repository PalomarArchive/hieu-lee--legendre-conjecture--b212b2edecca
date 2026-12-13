module

public import LegendreConjecture.IntervalPowers
public import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# An abc bound for the number of prime-power filter factors

Among three distinct proper prime powers between consecutive squares, one must
have exponent at least seven. Applying abc to it, a second power and their
difference gives a bound on the interval anchor.
-/

public section

namespace LegendreConjecture.PrimePowerFilter

open UniqueFactorizationMonoid (radical radical_mul_dvd radical_pow_of_prime)

/-- The natural-number abc inequality at exponent 84/83 with constant `K`. -/
@[expose] def AbcEightyFourOverEightyThree (K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a + b = c → a.Coprime b →
    c ^ 83 ≤ K * radical (a * b * c) ^ 84

private theorem power_of_mem {n m : ℕ} (hm : m ∈ properPrimePowers n) :
    ∃ p r : ℕ, p.Prime ∧ (r = 3 ∨ r = 5 ∨ 7 ≤ r) ∧
      p ^ r = m ∧ p ^ r ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2) := by
  obtain ⟨hI, hnprime, hpow⟩ := Finset.mem_filter.1 hm
  obtain ⟨p, r, hp, hr, rfl⟩ := (isPrimePow_nat_iff m).1 hpow
  have hI' : p ^ r ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2) := Finset.mem_Ioo.1 hI
  have hr1 : r ≠ 1 := by
    rintro rfl
    exact hnprime (by simpa using hp)
  have hrodd : Odd r := by
    rw [← Nat.not_even_iff_odd]
    rintro ⟨k, hk⟩
    rw [hk, ← two_mul, pow_mul, pow_right_comm] at hI'
    rcases le_or_gt (p ^ k) n with h | h
    · exact hI'.1.not_ge (Nat.pow_le_pow_left h 2)
    · exact hI'.2.not_ge (Nat.pow_le_pow_left h 2)
  obtain ⟨k, hk⟩ := hrodd
  exact ⟨p, r, hp, by omega, rfl, hI'⟩

private theorem exists_large_exponent {n : ℕ} (h : 2 < (properPrimePowers n).card) :
    ∃ p r : ℕ, p.Prime ∧ 7 ≤ r ∧ p ^ r ∈ properPrimePowers n := by
  obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.1 h
  obtain ⟨p, r, hp, hr, hpr, hpI⟩ := power_of_mem hx
  obtain ⟨q, s, hq, hs, hqs, hqI⟩ := power_of_mem hy
  obtain ⟨t, u, ht, hu, htu, htI⟩ := power_of_mem hz
  by_contra! hnone
  have hr7 : r < 7 := lt_of_not_ge fun hr7 ↦ hnone p r hp hr7 (hpr ▸ hx)
  have hs7 : s < 7 := lt_of_not_ge fun hs7 ↦ hnone q s hq hs7 (hqs ▸ hy)
  have hu7 : u < 7 := lt_of_not_ge fun hu7 ↦ hnone t u ht hu7 (htu ▸ hz)
  have hdistinct {a b i j v w : ℕ} (hne : v ≠ w) (hi : 2 ≤ i)
      (ha : a ^ i = v) (hb : b ^ j = w)
      (haI : a ^ i ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2))
      (hbI : b ^ j ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2)) : i ≠ j := by
    rintro rfl
    have hab := eq_of_pow_mem_square_interval hi haI hbI
    exact hne (ha.symm.trans (hab ▸ hb))
  have hrs := hdistinct hxy (show 2 ≤ r by omega) hpr hqs hpI hqI
  have hru := hdistinct hxz (show 2 ≤ r by omega) hpr htu hpI htI
  have hsu := hdistinct hyz (show 2 ≤ s by omega) hqs htu hqI htI
  omega

private theorem anchor_bound_of_ordered_powers {K n p q r s : ℕ}
    (hABC : AbcEightyFourOverEightyThree K) (hn : 2 ≤ n)
    (hp : p.Prime) (hq : q.Prime) (hr : 0 < r) (hs : 0 < s)
    (hpI : p ^ r ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2))
    (hqI : q ^ s ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2))
    (hlt : p ^ r < q ^ s) (hbase : (p * q) ^ 84 ≤ (q ^ s) ^ 40) :
    n ^ 2 ≤ K * 2 ^ 84 := by
  let a := p ^ r
  let c := q ^ s
  let d := c - a
  have ha : n ^ 2 < a := hpI.1
  have hc : c < (n + 1) ^ 2 := hqI.2
  have hd : 0 < d := Nat.sub_pos_of_lt hlt
  have hadd : a + d = c := Nat.add_sub_of_le hlt.le
  have hdle : d ≤ 2 * n := by
    nlinarith [hadd]
  have hpq : p ≠ q := by
    rintro rfl
    have hrs : r < s := lt_of_not_ge fun h ↦
      hlt.not_ge (Nat.pow_le_pow_right hp.pos h)
    have hdouble : 2 * a ≤ c := calc
      2 * a ≤ p * a := Nat.mul_le_mul_right _ hp.two_le
      _ = p ^ (r + 1) := (pow_succ' _ _).symm
      _ ≤ c := Nat.pow_le_pow_right hp.pos hrs
    nlinarith only [ha, hdle, hadd, hdouble, Nat.mul_le_mul_left n hn]
  have hcop : a.Coprime d :=
    (Nat.coprime_sub_self_right hlt.le).2 (Nat.coprime_pow_primes r s hp hq hpq)
  have hra : radical a = p := by
    simpa [a] using radical_pow_of_prime (Nat.prime_iff.1 hp) hr.ne'
  have hrc : radical c = q := by
    simpa [c] using radical_pow_of_prime (Nat.prime_iff.1 hq) hs.ne'
  have hrad : radical (a * d * c) ≤ p * q * d := calc
    _ ≤ radical (a * d) * radical c :=
      Nat.le_of_dvd (by positivity) radical_mul_dvd
    _ ≤ (radical a * radical d) * radical c :=
      Nat.mul_le_mul_right _ (Nat.le_of_dvd (by positivity) radical_mul_dvd)
    _ ≤ p * q * d := by
      rw [hra, hrc, mul_right_comm p q d]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.radical_le_self_iff.2 hd.ne'))
  have hcpos : 0 < c := hlt.pos
  have habc := hABC a d c ha.pos hd hadd hcop
  have hbound : c ^ 40 * c ^ 43 ≤ c ^ 40 * (K * (2 * n) ^ 84) := calc
    _ = c ^ 83 := (pow_add c 40 43).symm
    _ ≤ K * radical (a * d * c) ^ 84 := habc
    _ ≤ K * (p * q * d) ^ 84 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad _)
    _ ≤ _ := by
      rw [mul_pow, mul_left_comm K]
      exact Nat.mul_le_mul hbase (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdle _))
  have h43 := Nat.le_of_mul_le_mul_left hbound (pow_pos hcpos 40)
  have hn43 : (n ^ 2) ^ 43 ≤ c ^ 43 := Nat.pow_le_pow_left hqI.1.le _
  have hcancel : n ^ 84 * n ^ 2 ≤ n ^ 84 * (K * 2 ^ 84) := calc
    _ = (n ^ 2) ^ 43 := by rw [← pow_add, ← pow_mul]
    _ ≤ _ := hn43.trans (h43.trans_eq (by rw [mul_pow]; ac_rfl))
  exact Nat.le_of_mul_le_mul_left hcancel (pow_pos (by omega) 84)

/-- The square interval has at most two proper prime powers above the abc threshold. -/
theorem card_properPrimePowers_le_two_of_abc {K n : ℕ} (hABC : AbcEightyFourOverEightyThree K)
    (hlarge : K * 2 ^ 84 < n ^ 2) : (properPrimePowers n).card ≤ 2 := by
  have hK : 0 < K := by
    by_contra! hK
    exact (pow_pos (by decide : 0 < (2 : ℕ)) 83).not_ge (by
      simpa only [show K = 0 by omega, zero_mul] using
        hABC 1 1 2 (by decide) (by decide) rfl (by decide))
  have hn : 2 ≤ n := by
    by_contra! hn
    have hn2 : n ^ 2 ≤ 1 := by
      simpa only [one_pow] using Nat.pow_le_pow_left (show n ≤ 1 by omega) 2
    exact hlarge.not_ge (hn2.trans (Nat.mul_pos hK (by positivity)))
  by_contra! hcard
  obtain ⟨p, r, hp, hr, hpmem⟩ := exists_large_exponent hcard
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (show 1 < (properPrimePowers n).card by omega)
  have hother : ∃ m ∈ properPrimePowers n, p ^ r ≠ m := by
    by_cases h : p ^ r = x
    · exact ⟨y, hy, h.trans_ne hxy⟩
    · exact ⟨x, hx, h⟩
  obtain ⟨m, hm, hne⟩ := hother
  obtain ⟨q, s, hq, hs, rfl, hqI⟩ := power_of_mem hm
  have hpI : p ^ r ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2) :=
    Finset.mem_Ioo.1 (Finset.mem_filter.1 hpmem).1
  have hbase {c : ℕ} (hpc : p ^ r ≤ c) (hqc : q ^ s ≤ c) :
      (p * q) ^ 84 ≤ c ^ 40 := by
    have hp84 : p ^ 84 ≤ c ^ 12 := calc
      _ = (p ^ 7) ^ 12 := pow_mul p 7 12
      _ ≤ _ := Nat.pow_le_pow_left ((Nat.pow_le_pow_right hp.pos hr).trans hpc) _
    have hq84 : q ^ 84 ≤ c ^ 28 := calc
      _ = (q ^ 3) ^ 28 := pow_mul q 3 28
      _ ≤ _ := Nat.pow_le_pow_left ((Nat.pow_le_pow_right hq.pos (by omega)).trans hqc) _
    rw [mul_pow, show 40 = 12 + 28 by decide, pow_add]
    exact Nat.mul_le_mul hp84 hq84
  apply hlarge.not_ge
  rcases lt_or_gt_of_ne hne with h | h
  · exact anchor_bound_of_ordered_powers hABC hn hp hq (by omega) (by omega)
      hpI hqI h (hbase h.le le_rfl)
  · exact anchor_bound_of_ordered_powers hABC hn hq hp (by omega) (by omega)
      hqI hpI h (by rw [mul_comm]; exact hbase le_rfl h.le)

/-- If the abc inequality holds with some constant, every sufficiently large
square interval contains at most two proper prime powers. -/
theorem eventually_card_properPrimePowers_le_two
    (hABC : ∃ K, AbcEightyFourOverEightyThree K) :
    ∃ N : ℕ, ∀ n ≥ N, (properPrimePowers n).card ≤ 2 := by
  obtain ⟨K, hK⟩ := hABC
  refine ⟨K * 2 ^ 84 + 1, fun n hn ↦ card_properPrimePowers_le_two_of_abc hK ?_⟩
  exact (show K * 2 ^ 84 < n by omega).trans_le (Nat.le_self_pow (by decide) n)

end LegendreConjecture.PrimePowerFilter

/-- info: 'LegendreConjecture.PrimePowerFilter.card_properPrimePowers_le_two_of_abc'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.PrimePowerFilter.card_properPrimePowers_le_two_of_abc

/-- info: 'LegendreConjecture.PrimePowerFilter.eventually_card_properPrimePowers_le_two'
    depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.PrimePowerFilter.eventually_card_properPrimePowers_le_two
