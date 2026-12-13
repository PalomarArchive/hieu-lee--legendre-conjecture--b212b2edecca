module

public import LegendreConjecture.PrimeFrequencySeparation
public import LegendreConjecture.ResonanceBox

public section

namespace LegendreConjecture.OrbitResonance

open scoped BigOperators

/-- Logarithmic frequencies for powers of distinct odd primes are injective on the box, with
one-coordinate shifted resonances and a common lower bound for all nonzero gaps. -/
theorem prime_power_box_gaps {P : Finset ℕ} {D B : ℕ} {T : ℝ}
    (r : ℕ → ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Odd p) (hr : ∀ p ∈ P, 0 < r p)
    (hD : 0 < D) (hDodd : Odd D)
    (hB : 1 ≤ B) (hDB : D ≤ B) (hpB : ∀ p ∈ P, 2 * p ^ r p ≤ B)
    (hT : 0 < T) (m : ↥P → ℕ) :
    let u (p : ↥P) := T * Real.log (2 * (p.val : ℝ) ^ r p.val / (D : ℝ))
    let δ := T * (1 / (B : ℝ) ^ (2 * ((∑ p, m p) + 1)))
    Function.Injective (freq (m := m) u) ∧
      (∀ i : ↥P, ∀ e f : Box m, freq u e - freq u f + u i = 0 ↔
        ∀ j, (f j).val = (e j).val + if j = i then 1 else 0) ∧
      (∀ e f : Box m, freq u e - freq u f + 0 ≠ 0 → δ ≤ |freq u e - freq u f + 0|) ∧
      (∀ i : ↥P, ∀ e f : Box m, freq u e - freq u f + u i ≠ 0 →
        δ ≤ |freq u e - freq u f + u i|) := by
  intro u δ
  let k := (∑ p, m p) + 1
  let extend (a : ↥P → ℕ) (p : ℕ) := if hp : p ∈ P then a ⟨p, hp⟩ else 0
  let frequency (a : ↥P → ℕ) : ℝ := ∑ p, (a p : ℝ) * u p
  have sum_extend (a : ↥P → ℕ) : ∑ p ∈ P, extend a p = ∑ p, a p := by
    rw [Finset.sum_subtype P (fun _ ↦ Iff.rfl)]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [extend, p.property]
  have frequency_eq (a : ↥P → ℕ) :
      frequency a = T * ∑ p ∈ P, (extend a p : ℝ) * Real.log (2 * (p : ℝ) ^ r p / (D : ℝ)) := by
    dsimp only [frequency]
    rw [Finset.mul_sum, Finset.sum_subtype P (fun _ ↦ Iff.rfl)]
    apply Finset.sum_congr rfl
    intro p _
    simp only [extend, p.property, dite_true, u]
    exact mul_left_comm _ _ _
  have gap {a b : ↥P → ℕ} (ha : ∑ p, a p ≤ k) (hb : ∑ p, b p ≤ k) (hne : a ≠ b) :
      δ ≤ |frequency a - frequency b| := by
    obtain ⟨p, hp⟩ := Function.ne_iff.mp hne
    have hdiff : ∃ q ∈ P, extend a q ≠ extend b q :=
      ⟨p.val, p.property, by simpa [extend, p.property] using hp⟩
    rw [frequency_eq, frequency_eq, ← mul_sub, abs_mul, abs_of_pos hT]
    exact mul_le_mul_of_nonneg_left
      (prime_power_frequency_separation r hP hr hD hDodd hB hDB hpB
        (by rwa [sum_extend]) (by rwa [sum_extend]) hdiff) hT.le
  have hB' : 0 < (B : ℝ) := by exact_mod_cast Nat.zero_lt_one.trans_le hB
  have hδ : 0 < δ := mul_pos hT (one_div_pos.mpr (pow_pos hB' _))
  have zero_iff {a b : ↥P → ℕ} (ha : ∑ p, a p ≤ k) (hb : ∑ p, b p ≤ k) :
      frequency a - frequency b = 0 ↔ a = b := by
    constructor
    · intro hz
      by_contra hne
      have hgap := gap ha hb hne
      rw [hz, abs_zero] at hgap
      exact (not_le_of_gt hδ) hgap
    · rintro rfl
      exact sub_self _
  let exponents (e : Box m) (p : ↥P) := (e p).val
  let step (i p : ↥P) : ℕ := if p = i then 1 else 0
  have sum_exponents (e : Box m) : ∑ p, exponents e p ≤ ∑ p, m p :=
    Finset.sum_le_sum fun p _ ↦ Nat.le_of_lt_succ (e p).isLt
  have box_bound (e : Box m) : ∑ p, exponents e p ≤ k :=
    (sum_exponents e).trans (Nat.le_succ _)
  have step_bound (i : ↥P) (e : Box m) : ∑ p, (exponents e p + step i p) ≤ k := by
    rw [Finset.sum_add_distrib]
    simpa [step, k] using Nat.add_le_add_right (sum_exponents e) 1
  have step_frequency (i : ↥P) (e : Box m) :
      frequency (fun p ↦ exponents e p + step i p) = freq u e + u i := by
    simp only [frequency, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    change freq u e + (∑ p, (step i p : ℝ) * u p) = _
    congr 1
    simp [step, apply_ite, ite_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e f hef
    have h := (zero_iff (box_bound e) (box_bound f)).mp (sub_eq_zero.mpr hef)
    exact funext fun p ↦ Fin.ext (congrFun h p)
  · intro i e f
    rw [sub_add_eq_add_sub, ← step_frequency]
    exact (zero_iff (step_bound i e) (box_bound f)).trans
      ⟨fun h j ↦ (congrFun h j).symm, fun h ↦ funext fun j ↦ (h j).symm⟩
  · intro e f hne
    rw [add_zero] at hne ⊢
    exact gap (box_bound e) (box_bound f) (mt (zero_iff (box_bound e) (box_bound f)).mpr hne)
  · intro i e f hne
    rw [sub_add_eq_add_sub, ← step_frequency] at hne ⊢
    exact gap (step_bound i e) (box_bound f)
      (mt (zero_iff (step_bound i e) (box_bound f)).mpr hne)

end LegendreConjecture.OrbitResonance

/-- info: 'LegendreConjecture.OrbitResonance.prime_power_box_gaps' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OrbitResonance.prime_power_box_gaps
