module

public import Mathlib

public section

namespace LegendreConjecture.Checked

open NumberField IsDedekindDomain
open scoped Classical

theorem rational_radical_le (a : Fin 4 → ℚ) (m : ℕ) (hm : 0 < m)
    (ha : ∀ i, ∃ z : ℤ, a i = (z : ℚ) ∧ (z.natAbs ∣ m)) :
    (∑ᶠ v : HeightOneSpectrum (𝓞 ℚ),
      if ∀ i j, v.valuation ℚ (a i) = v.valuation ℚ (a j) then 0
      else Real.log (Ideal.absNorm v.asIdeal) / Module.finrank ℚ ℚ) ≤
      Real.log (m.primeFactors.prod id : ℕ) := by
  let e : HeightOneSpectrum (𝓞 ℚ) ≃ {p : ℕ // p.Prime} := Rat.HeightOneSpectrum.primesEquiv
  let eℤ := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have hnorm (v : HeightOneSpectrum (𝓞 ℚ)) : v.asIdeal.absNorm = (e v : ℕ) := by
    let n := Rat.HeightOneSpectrum.natGenerator v
    let J : Ideal ℤ := Ideal.span {(n : ℤ)}
    have hJ : J = v.asIdeal.map eℤ := Rat.HeightOneSpectrum.span_natGenerator v
    change v.asIdeal.absNorm = n
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
    exact (Nat.card_congr (Ideal.quotientEquiv v.asIdeal J eℤ hJ).toEquiv).trans
      (Int.card_ideal_quot n)
  have hval (v : HeightOneSpectrum (𝓞 ℚ)) (hv : ¬ (e v : ℕ) ∣ m) (i : Fin 4) :
      v.valuation ℚ (a i) = 1 := by
    obtain ⟨z, hz, hd⟩ := ha i
    rw [hz, ← map_intCast (algebraMap (𝓞 ℚ) ℚ) z,
      HeightOneSpectrum.valuation_eq_one_iff_notMem]
    intro hzv
    have hzv' : z ∈ v.asIdeal.map eℤ := by
      simpa only [map_intCast, Int.cast_id] using (Ideal.apply_mem_of_equiv_iff (f := eℤ)).mpr hzv
    rw [← Rat.HeightOneSpectrum.span_natGenerator, Ideal.mem_span_singleton] at hzv'
    have hd' : Rat.HeightOneSpectrum.natGenerator v ∣ z.natAbs := by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hzv'
    exact hv (hd'.trans hd)
  let term (v : HeightOneSpectrum (𝓞 ℚ)) : ℝ :=
    if ∀ i j, v.valuation ℚ (a i) = v.valuation ℚ (a j) then 0
    else Real.log v.asIdeal.absNorm / Module.finrank ℚ ℚ
  let s := m.primeFactors.subtype Nat.Prime
  change (∑ᶠ v, term v) ≤ _
  calc
    (∑ᶠ v, term v) = ∑ᶠ p, term (e.symm p) := (finsum_comp_equiv e.symm).symm
    _ = ∑ p ∈ s, term (e.symm p) := by
      apply finsum_eq_sum_of_support_subset
      intro p hp
      change term (e.symm p) ≠ 0 at hp
      by_contra h
      have hd : ¬ (e (e.symm p) : ℕ) ∣ m := by
        rw [e.apply_symm_apply]
        exact fun hd ↦ h (Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨p.2, hd, hm.ne'⟩))
      exact hp (ite_eq_left fun i j ↦ (hval _ hd i).trans (hval _ hd j).symm)
    _ ≤ ∑ p ∈ s, Real.log (p : ℕ) := by
      apply Finset.sum_le_sum
      intro p _
      dsimp only [term]
      rw [hnorm, e.apply_symm_apply, Module.finrank_self, Nat.cast_one, div_one]
      split
      · exact Real.log_nonneg (by exact_mod_cast p.2.one_le)
      · exact le_rfl
    _ = ∑ p ∈ m.primeFactors, Real.log p :=
      Finset.sum_subtype_of_mem (fun p : ℕ ↦ Real.log p) fun _ hp ↦ (Nat.mem_primeFactors.mp hp).1
    _ = Real.log (m.primeFactors.prod id : ℕ) := by
      rw [Nat.cast_prod, Real.log_prod]
      · rfl
      · intro p hp
        exact_mod_cast (Nat.mem_primeFactors.mp hp).1.ne_zero

end LegendreConjecture.Checked

/-- info: 'LegendreConjecture.Checked.rational_radical_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.rational_radical_le
