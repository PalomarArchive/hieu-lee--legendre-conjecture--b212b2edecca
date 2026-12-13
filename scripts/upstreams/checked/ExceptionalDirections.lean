module

public import Mathlib

public section

namespace LegendreConjecture.Checked

open MvPolynomial

private theorem eval_scale {Q : MvPolynomial (Fin 3) ℚ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) (b : ℚ) (a : Fin 3 → ℚ) :
    eval (fun i => b * a i) Q = b ^ n * eval a Q := by
  simp only [← eval₂_id, eval₂_eq', RingHom.id_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_apply, ← hQ.degree_eq_sum_deg_support hd]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private theorem finite_slopes (Q : MvPolynomial (Fin 3) ℚ)
    (hQ : Q.IsHomogeneous Q.totalDegree) (hX : ¬ X 0 ∣ Q) :
    ∃ S : Finset ℚ, ∀ b c : ℚ, b ≠ 0 → eval ![0,b,c] Q = 0 → c / b ∈ S := by
  classical
  let F : Polynomial ℚ := aeval ![0, 1, Polynomial.X] Q
  have hF_eval (t : ℚ) : F.eval t = eval ![0,1,t] Q := by
    change Polynomial.aeval t (aeval ![0, 1, Polynomial.X] Q) = _
    rw [MvPolynomial.comp_aeval_apply]
    change eval (fun i => Polynomial.aeval t (![0, 1, Polynomial.X] i)) Q = _
    apply congrArg (fun a => eval a Q)
    funext i
    fin_cases i <;> simp
  have hscale (b c : ℚ) (hb : b ≠ 0) :
      eval ![0,b,c] Q = b ^ Q.totalDegree * F.eval (c / b) := by
    rw [hF_eval, ← eval_scale hQ]
    apply congrArg (fun a => eval a Q)
    funext i
    fin_cases i <;> simp [← mul_div_assoc, hb]
  have hF : F ≠ 0 := by
    intro hzero
    let E := finSuccEquiv ℚ 2
    have hconst : Polynomial.eval 0 (E Q) = 0 := by
      apply MvPolynomial.funext_set ![({0} : Set ℚ)ᶜ, Set.univ]
      · intro i
        fin_cases i
        · exact (Set.finite_singleton 0).infinite_compl
        · exact Set.infinite_univ
      · intro a ha
        have hb : a 0 ≠ 0 := by simpa using ha 0 (Set.mem_univ 0)
        rw [map_zero, eval_polynomial_eval_finSuccEquiv, map_zero]
        have ha' : Fin.cases 0 a = (![0,a 0,a 1] : Fin 3 → ℚ) := by
          funext i
          fin_cases i <;> rfl
        rw [ha', hscale _ _ hb, hzero]
        simp
    apply hX
    have hdvd : Polynomial.X ∣ E Q := by
      rw [Polynomial.X_dvd_iff]
      exact (Polynomial.coeff_zero_eq_eval_zero _).trans hconst
    obtain ⟨T, hT⟩ := hdvd
    refine ⟨E.symm T, E.injective ?_⟩
    rw [map_mul, E.apply_symm_apply, show E (X 0) = Polynomial.X from finSuccEquiv_X_zero]
    exact hT
  refine ⟨F.roots.toFinset, fun b c hb hzero => ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hF]
  rw [hscale b c hb] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hb)

theorem exceptional_directions (P : MvPolynomial (Fin 3) ℚ) (hP : P ≠ 0)
    (hh : P.IsHomogeneous P.totalDegree) :
    ∃ Q : MvPolynomial (Fin 3) ℚ, ∃ S : Finset ℚ,
      (∀ a : Fin 3 → ℚ, a 0 ≠ 0 → MvPolynomial.eval a P = 0 → MvPolynomial.eval a Q = 0) ∧
      (∀ b c : ℚ, b ≠ 0 → MvPolynomial.eval ![0,b,c] Q = 0 → c / b ∈ S) := by
  classical
  induction P using (measure (fun P : MvPolynomial (Fin 3) ℚ => P.totalDegree)).wf.induction with
  | h P ih =>
    by_cases hX : X 0 ∣ P
    · obtain ⟨R, rfl⟩ := hX
      have hR : R ≠ 0 := by
        intro hr
        simp [hr] at hP
      have hdeg : (X 0 * R).totalDegree = 1 + R.totalDegree := by
        rw [totalDegree_mul_of_isDomain (X_ne_zero _) hR, totalDegree_X]
      have hhom : R.IsHomogeneous R.totalDegree := by
        intro d hd
        change Finsupp.weight (fun _ : Fin 3 => (1 : ℕ)) d = R.totalDegree
        rw [← Finsupp.degree_eq_weight_one]
        have hmem : Finsupp.single 0 1 + d ∈ (X 0 * R).support := by
          simpa only [mem_support_iff, coeff_X_mul] using hd
        have hsum := (hh.degree_eq_sum_deg_support hmem).symm
        change (Finsupp.single 0 1 + d).degree = (X 0 * R).totalDegree at hsum
        rw [map_add, Finsupp.degree_single, hdeg] at hsum
        exact Nat.add_left_cancel hsum
      have hlt : R.totalDegree < (X 0 * R).totalDegree := by omega
      obtain ⟨Q, S, hQR, hS⟩ := ih R hlt hR hhom
      refine ⟨Q, S, fun a ha hzero => hQR a ha ?_, hS⟩
      rw [map_mul, eval_X] at hzero
      exact (mul_eq_zero.mp hzero).resolve_left ha
    · obtain ⟨S, hS⟩ := finite_slopes P hh hX
      exact ⟨P, S, fun _ _ hzero => hzero, hS⟩

end LegendreConjecture.Checked

/-- info: 'LegendreConjecture.Checked.exceptional_directions' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.exceptional_directions
