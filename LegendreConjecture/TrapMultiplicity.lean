module

public import LegendreConjecture.ZetaTrapAnalytic

/-! Counting trapped derivative zeros with their analytic multiplicities. -/

@[expose] public section

namespace ZetaPrimeTrap

open LegendreConjecture.OneSidedZeros

private theorem ordinate_not_in_open_gap (γ : PositiveZeroOrdinates) (i j : ℕ) :
    γ.ordinate j ∉ Set.Ioo (γ.ordinate i) (γ.ordinate (i + 1)) := by
  intro hj
  rcases le_or_gt j i with hji | hij
  · exact hj.1.not_ge (γ.monotone_ordinate hji)
  · exact hj.2.not_ge (γ.monotone_ordinate (Nat.succ_le_of_lt hij))

/-- Each selected spacing contributes one to the count of derivative zeros with multiplicity. -/
theorem trap_image_count (γ : PositiveZeroOrdinates) (S : Finset ℕ) (z : ℕ → ℂ)
    (h : ∀ i ∈ S,
      (γ.ordinate i = γ.ordinate (i + 1) ∧ z i = atHeight 0 (γ.ordinate i)) ∨
      ((z i).im ∈ Set.Ioo (γ.ordinate i) (γ.ordinate (i + 1)) ∧
        deriv riemannZeta (z i) = 0 ∧ analyticOrderNatAt (deriv riemannZeta) (z i) = 1)) :
    (∀ p ∈ S.image z, deriv riemannZeta p = 0) ∧
    S.card ≤ ∑ p ∈ S.image z, analyticOrderNatAt (deriv riemannZeta) p := by
  classical
  have fiber_bound (p : ℂ) (hp : p ∈ S.image z) :
      deriv riemannZeta p = 0 ∧
        (S.filter fun j ↦ z j = p).card ≤ analyticOrderNatAt (deriv riemannZeta) p := by
    obtain ⟨i, hi, hip⟩ := Finset.mem_image.mp hp
    let F := S.filter fun j ↦ z j = p
    have hiF : i ∈ F := Finset.mem_filter.mpr ⟨hi, hip⟩
    rcases h i hi with ⟨_, hiz⟩ | ⟨hgap, hzero, horder⟩
    · have hp_eq : p = atHeight 0 (γ.ordinate i) := hip.symm.trans hiz
      have hp_im : p.im = γ.ordinate i := by simp [hp_eq]
      have hp_pos : 0 < p.im := hp_im ▸ (γ.is_zero i).1
      have hp_zero : riemannZeta p = 0 := hp_eq ▸ (γ.is_zero i).2
      have hrepeat (j : ℕ) (hj : j ∈ F) :
          γ.ordinate j = p.im ∧ γ.ordinate j = γ.ordinate (j + 1) := by
        obtain ⟨hjS, hjp⟩ := Finset.mem_filter.mp hj
        rcases h j hjS with ⟨heq, hjz⟩ | ⟨hjgap, _, _⟩
        · exact ⟨by simpa using congrArg Complex.im (hjz.symm.trans hjp), heq⟩
        · exact (ordinate_not_in_open_gap γ j i (by simpa [hjp, hp_im] using hjgap)).elim
      let m := F.max' ⟨i, hiF⟩
      have hm := hrepeat m (F.max'_mem ⟨i, hiF⟩)
      have hnext : m + 1 ∉ F := by
        intro hmF
        exact (Nat.not_succ_le_self m) (F.le_max' (m + 1) hmF)
      have hmem (j : ℕ) (hj : j ∈ insert (m + 1) F) : γ.ordinate j = p.im := by
        rcases Finset.mem_insert.mp hj with rfl | hjF
        · exact hm.2.symm.trans hm.1
        · exact (hrepeat j hjF).1
      have hmult : Nat.card {j // γ.ordinate j = p.im} = analyticOrderNatAt riemannZeta p := by
        rw [γ.multiplicity p.im hp_pos, hp_im, ← hp_eq]
      have hmult_pos := analyticOrderNatAt_riemannZeta_pos hp_zero hp_pos
      have : Finite {j // γ.ordinate j = p.im} :=
        Nat.finite_of_card_ne_zero (hmult.symm ▸ hmult_pos.ne')
      have hcard : F.card + 1 ≤ analyticOrderNatAt riemannZeta p := by
        rw [← Finset.card_insert_of_notMem hnext, ← Nat.card_eq_finsetCard, ← hmult]
        exact Nat.card_le_card_of_injective
          (fun j : (insert (m + 1) F : Finset ℕ) ↦
            (⟨j, hmem j j.property⟩ : {j // γ.ordinate j = p.im}))
          (fun _ _ heq ↦ Subtype.ext (congrArg (fun j : {j // γ.ordinate j = p.im} ↦ j.val) heq))
      have horder : analyticOrderNatAt (deriv riemannZeta) p =
          analyticOrderNatAt riemannZeta p - 1 := by
        simp only [analyticOrderNatAt, derivative_order_at_zeta_zero hp_zero hp_pos,
          ENat.toNat_natCast]
      have hbound : F.card ≤ analyticOrderNatAt (deriv riemannZeta) p := by omega
      exact ⟨apply_eq_zero_of_analyticOrderNatAt_ne_zero
        ((Finset.card_pos.mpr ⟨i, hiF⟩).trans_le hbound).ne', hbound⟩
    · rw [hip] at hgap hzero horder
      refine ⟨hzero, ?_⟩
      rw [horder]
      apply Finset.card_le_one.mpr
      have heq (j : ℕ) (hj : j ∈ F) : j = i := by
        obtain ⟨hjS, hjp⟩ := Finset.mem_filter.mp hj
        rcases h j hjS with ⟨_, hjz⟩ | ⟨hjgap, _, _⟩
        · have hji : p.im = γ.ordinate j := by rw [← hjp, hjz, atHeight_im]
          exact (ordinate_not_in_open_gap γ i j (hji ▸ hgap)).elim
        · by_contra hne
          exact Set.disjoint_left.mp (disjoint_consecutive_spacing_heights γ hne)
            (hjp ▸ hjgap) hgap
      exact fun j hj k hk ↦ (heq j hj).trans (heq k hk).symm
  refine ⟨fun p hp ↦ (fiber_bound p hp).1, ?_⟩
  rw [Finset.card_eq_sum_card_image z S]
  exact Finset.sum_le_sum fun p hp ↦ (fiber_bound p hp).2

end ZetaPrimeTrap

/-- info: 'ZetaPrimeTrap.trap_image_count' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ZetaPrimeTrap.trap_image_count
