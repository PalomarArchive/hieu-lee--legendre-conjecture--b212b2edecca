module

public import LegendreConjecture.PrimeBoxGaps
public import LegendreConjecture.BoxCosine

public section

namespace LegendreConjecture.OrbitResonance

open scoped BigOperators

/-- The explicit frequency gap for powers of distinct odd primes gives a sufficient condition
for the weighted cosine sum to exceed `b` in the window. -/
theorem exists_prime_power_cosine_gt {P : Finset ℕ} {D B : ℕ} {T : ℝ}
    (r : ℕ → ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Odd p) (hr : ∀ p ∈ P, 0 < r p)
    (hD : 0 < D) (hDodd : Odd D)
    (hB : 1 ≤ B) (hDB : D ≤ B) (hpB : ∀ p ∈ P, 2 * p ^ r p ≤ B)
    (hT : 0 < T) (m : ↥P → ℕ) (θ d : ↥P → ℝ) (a H b : ℝ)
    (hH : 0 < H) (hb : 0 ≤ b) (hd : ∀ i, 0 ≤ d i) :
    let u (p : ↥P) := T * Real.log (2 * (p.val : ℝ) ^ r p.val / (D : ℝ))
    let δ := T * (1 / (B : ℝ) ^ (2 * ((∑ p, m p) + 1)))
    let E := 2 / (H * δ) * (Fintype.card (Box m) : ℝ)
    b * (1 + E) < (∑ i, d i * ((m i : ℝ) / (m i + 1) - E)) →
      ∃ t ∈ Set.Icc a (a + H), b < ∑ p, d p * Real.cos (u p * t - θ p) := by
  intro u δ E hgt
  obtain ⟨hinj, hres, hgap0, hgap⟩ := prime_power_box_gaps r hP hr hD hDodd hB hDB hpB hT m
  have hB' : 0 < (B : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_one.trans_le hB)
  have hδ : 0 < δ := mul_pos hT (one_div_pos.mpr (pow_pos hB' _))
  exact exists_box_cosine_gt m u θ d a H δ b hH hδ hb hd hinj hres hgap0 hgap hgt

end LegendreConjecture.OrbitResonance

/-- info: 'LegendreConjecture.OrbitResonance.exists_prime_power_cosine_gt' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OrbitResonance.exists_prime_power_cosine_gt
