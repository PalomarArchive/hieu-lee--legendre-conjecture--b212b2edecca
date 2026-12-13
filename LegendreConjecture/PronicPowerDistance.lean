module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Nat.PrimeFin

import Mathlib.Algebra.Order.Monoid.Unbundled.MinMax
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

/-!
# Distance from the pronic half-integer to higher prime powers

An explicit abc bound with exponent `9/8` gives lower bounds on the distance of
higher prime powers from `n(n + 1) + 1/2`.
-/

public section

namespace LegendreConjecture

/-- The abc inequality with exponent `9/8`, raised to the eighth power. -/
@[expose] def AbcNineEighths (K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
    a.Coprime b → a.Coprime c → b.Coprime c → a + b = c →
    c ^ 8 ≤ K * (a * b * c).primeFactors.prod id ^ 9

/-- Remove the gcd from a pair before applying an integer abc bound. -/
theorem abc_max_pow_le {k K A B R : ℕ}
    (habc : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
      a.Coprime b → a.Coprime c → b.Coprime c → a + b = c →
      c ^ k ≤ K * (a * b * c).primeFactors.prod id ^ (k + 1))
    (hA : 0 < A) (hB : 0 < B) (hne : A ≠ B) (hR : 0 < R)
    (hsupport : (A * B).primeFactors ⊆ R.primeFactors) :
    (max A B) ^ k ≤ K * R ^ (k + 1) * (Nat.dist A B) ^ (k + 1) := by
  let a := min A B
  let b := max A B
  have ha : 0 < a := lt_min hA hB
  have hab : a < b := by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa [a, b, min_eq_left h.le, max_eq_right h.le] using h
    · simpa [a, b, min_eq_right h.le, max_eq_left h.le] using h
  obtain ⟨g, u, v, hg, huv, hu, hv⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b ha)
  have hu_pos : 0 < u := by
    by_contra! h
    simp [show u = 0 by omega, hu] at ha
  have huv_lt : u < v := Nat.lt_of_mul_lt_mul_right (by rwa [← hu, ← hv])
  have hv_pos : 0 < v := hu_pos.trans huv_lt
  let d := v - u
  have hd : 0 < d := Nat.sub_pos_of_lt huv_lt
  have hsum : u + d = v := by omega
  have hdist : Nat.dist A B = d * g := by
    rw [Nat.dist_eq_max_sub_min]
    change b - a = d * g
    rw [hv, hu, Nat.sub_mul]
  have hud : u.Coprime d := by
    rw [← Nat.coprime_self_add_right, hsum]
    exact huv
  have hdv : d.Coprime v := by
    rw [← hsum, Nat.coprime_add_self_right]
    exact hud.symm
  have huv_dvd : u * v ∣ A * B := by
    rw [← min_mul_max A B]
    exact Nat.mul_dvd_mul ⟨g, hu⟩ ⟨g, hv⟩
  have hsubset : (u * d * v).primeFactors ⊆ (R * d).primeFactors := by
    rw [show u * d * v = u * v * d by ac_rfl,
      Nat.primeFactors_mul (Nat.mul_pos hu_pos hv_pos).ne' hd.ne',
      Nat.primeFactors_mul hR.ne' hd.ne']
    exact Finset.union_subset_union_left
      ((Nat.primeFactors_mono huv_dvd (Nat.mul_pos hA hB).ne').trans hsupport)
  have hrad : (u * d * v).primeFactors.prod id ≤ R * d :=
    Nat.le_of_dvd (Nat.mul_pos hR hd)
      ((Finset.prod_dvd_prod_of_subset _ _ id hsubset).trans (Nat.prod_primeFactors_dvd _))
  change b ^ k ≤ _
  calc
    b ^ k = v ^ k * g ^ k := by rw [hv, mul_pow]
    _ ≤ (K * (R * d) ^ (k + 1)) * g ^ k :=
      Nat.mul_le_mul_right _ ((habc u d v hu_pos hd hv_pos hud huv hdv hsum).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad (k + 1))))
    _ ≤ (K * (R * d) ^ (k + 1)) * g ^ (k + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hg (Nat.le_succ k))
    _ = K * R ^ (k + 1) * (Nat.dist A B) ^ (k + 1) := by rw [hdist]; ring

private theorem odd_square_eq (n : ℕ) : (2 * n + 1) ^ 2 = 4 * (n * (n + 1)) + 1 := by
  ring

/-- The abc bound forces separation between the odd square and four times a higher prime
power in the square interval. -/
theorem odd_square_le_abc_prime_power_distance {K n p r : ℕ} (habc : AbcNineEighths K)
    (hn : 1 ≤ n) (hp : p.Prime) (hr : 3 ≤ r)
    (hlow : n ^ 2 < p ^ r) (hhigh : p ^ r < (n + 1) ^ 2) :
    2 * n + 1 ≤ K * 2 ^ 9 * (Nat.dist ((2 * n + 1) ^ 2) (4 * p ^ r)) ^ 9 := by
  let x := 2 * n + 1
  let D := Nat.dist (x ^ 2) (4 * p ^ r)
  have hx : 0 < x := by dsimp [x]; omega
  have hp_pow : 0 < p ^ r := Nat.zero_lt_of_lt hlow
  have hne : x ^ 2 ≠ 4 * p ^ r := by
    change (2 * n + 1) ^ 2 ≠ 4 * p ^ r
    rw [odd_square_eq]
    omega
  have hsupport : (x ^ 2 * (4 * p ^ r)).primeFactors ⊆ (2 * x * p).primeFactors := by
    rw [Nat.primeFactors_mul (pow_ne_zero _ hx.ne') (Nat.mul_pos (by decide : 0 < 4) hp_pow).ne',
      Nat.primeFactors_mul (by decide : (4 : ℕ) ≠ 0) hp_pow.ne',
      Nat.primeFactors_pow x (by decide), Nat.primeFactors_pow p (by omega : r ≠ 0),
      show (4 : ℕ) = 2 ^ 2 by decide, Nat.primeFactors_pow 2 (by decide),
      Nat.primeFactors_mul (Nat.mul_pos (by decide : 0 < 2) hx).ne' hp.ne_zero,
      Nat.primeFactors_mul (by decide : (2 : ℕ) ≠ 0) hx.ne', Finset.union_left_comm,
      ← Finset.union_assoc]
  have hp_cube : p ^ 3 ≤ x ^ 2 :=
    (Nat.pow_le_pow_right hp.pos hr).trans
      (hhigh.le.trans (Nat.pow_le_pow_left (by dsimp [x]; omega) 2))
  have hp_ninth : p ^ 9 ≤ x ^ 6 := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left hp_cube 3
  have hbound : (x ^ 2) ^ 8 ≤ K * (2 * x * p) ^ 9 * D ^ 9 :=
    (Nat.pow_le_pow_left (le_max_left _ _) 8).trans
      (abc_max_pow_le (k := 8) (K := K) habc (pow_pos hx _) (Nat.mul_pos (by decide) hp_pow) hne
        (Nat.mul_pos (Nat.mul_pos (by decide) hx) hp.pos) hsupport)
  change x ≤ K * 2 ^ 9 * D ^ 9
  apply (Nat.mul_le_mul_right_iff (pow_pos hx 15)).mp
  calc
    x * x ^ 15 = (x ^ 2) ^ 8 := by ring
    _ ≤ K * (2 * x * p) ^ 9 * D ^ 9 := hbound
    _ = (K * 2 ^ 9 * D ^ 9 * x ^ 9) * p ^ 9 := by ring
    _ ≤ (K * 2 ^ 9 * D ^ 9 * x ^ 9) * x ^ 6 := Nat.mul_le_mul_left _ hp_ninth
    _ = K * 2 ^ 9 * D ^ 9 * x ^ 15 := by ring

private theorem odd_square_dist_le_three_mul_pronic_dist (n m : ℕ) :
    Nat.dist ((2 * n + 1) ^ 2) (4 * m) ≤
      3 * Nat.dist (2 * m) (2 * n * (n + 1) + 1) := by
  let x := (2 * n + 1) ^ 2
  let y := 2 * n * (n + 1) + 1
  have hxy : x + 1 = 2 * y := by dsimp [x, y]; ring
  have hdist : Nat.dist x (2 * y) = 1 := by unfold Nat.dist; omega
  have hpos : 0 < Nat.dist (2 * m) y := by
    apply Nat.dist_pos_of_ne
    dsimp [y]
    rw [mul_assoc]
    omega
  change Nat.dist x (4 * m) ≤ 3 * Nat.dist (2 * m) y
  calc
    Nat.dist x (4 * m) ≤ Nat.dist x (2 * y) + Nat.dist (2 * y) (4 * m) :=
      Nat.dist.triangle_inequality _ _ _
    _ = 1 + 2 * Nat.dist (2 * m) y := by
      rw [hdist, show 4 * m = 2 * (2 * m) by ring, Nat.dist_mul_left, Nat.dist_comm y]
    _ ≤ 3 * Nat.dist (2 * m) y := by omega

/-- The abc distance bound at the pronic half-integer, in coordinates scaled by two. -/
theorem pronic_le_abc_prime_power_distance {K n p r : ℕ} (habc : AbcNineEighths K)
    (hn : 1 ≤ n) (hp : p.Prime) (hr : 3 ≤ r)
    (hlow : n ^ 2 < p ^ r) (hhigh : p ^ r < (n + 1) ^ 2) :
    2 * n + 1 ≤ K * 2 ^ 9 * 3 ^ 9 * (Nat.dist (2 * p ^ r) (2 * n * (n + 1) + 1)) ^ 9 := by
  calc
    2 * n + 1 ≤ K * 2 ^ 9 * (Nat.dist ((2 * n + 1) ^ 2) (4 * p ^ r)) ^ 9 :=
      odd_square_le_abc_prime_power_distance habc hn hp hr hlow hhigh
    _ ≤ K * 2 ^ 9 * (3 * Nat.dist (2 * p ^ r) (2 * n * (n + 1) + 1)) ^ 9 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (odd_square_dist_le_three_mul_pronic_dist n _) 9)
    _ = _ := by rw [mul_pow, mul_assoc (K * 2 ^ 9)]

/-- Every nonprime prime power inside a consecutive-square interval satisfies the pronic
distance bound. The interval excludes squares. -/
theorem pronic_le_abc_nonprime_prime_power_distance {K n m : ℕ} (habc : AbcNineEighths K)
    (hn : 1 ≤ n) (hm : IsPrimePow m) (hnp : ¬ m.Prime)
    (hlow : n ^ 2 < m) (hhigh : m < (n + 1) ^ 2) :
    2 * n + 1 ≤ K * 2 ^ 9 * 3 ^ 9 * (Nat.dist (2 * m) (2 * n * (n + 1) + 1)) ^ 9 := by
  obtain ⟨p, r, hp, hr, rfl⟩ := (isPrimePow_nat_iff _).1 hm
  have hr_one : r ≠ 1 := by
    rintro rfl
    exact hnp (by simpa using hp)
  have hr_two : r ≠ 2 := by
    rintro rfl
    by_cases h : p ≤ n
    · exact hlow.not_ge (Nat.pow_le_pow_left h 2)
    · exact hhigh.not_ge (Nat.pow_le_pow_left (by omega) 2)
  exact pronic_le_abc_prime_power_distance habc hn hp (by omega) hlow hhigh

end LegendreConjecture

/-- info: 'LegendreConjecture.odd_square_le_abc_prime_power_distance' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.odd_square_le_abc_prime_power_distance

/-- info: 'LegendreConjecture.pronic_le_abc_prime_power_distance' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.pronic_le_abc_prime_power_distance

/-- info: 'LegendreConjecture.pronic_le_abc_nonprime_prime_power_distance' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.pronic_le_abc_nonprime_prime_power_distance
