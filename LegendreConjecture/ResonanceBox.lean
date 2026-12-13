module

public import LegendreConjecture.OrbitResonance
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Ring

/-! Resonant pairs in a finite box of exponent vectors. -/

@[expose] public section

namespace LegendreConjecture.OrbitResonance

open Finset
open scoped ComplexConjugate

variable {κ : Type*} [Fintype κ]

/-- The exponent vectors with coordinate `i` between `0` and `m i`. -/
abbrev Box (m : κ → ℕ) := ∀ i, Fin (m i + 1)

variable {m : κ → ℕ}

/-- The linear frequency of an exponent vector. -/
noncomputable def freq (u : κ → ℝ) (e : Box m) : ℝ :=
  ∑ i, (e i).val * u i

/-- The Fourier coefficient with the negative phase of an exponent vector. -/
noncomputable def coeff (θ : κ → ℝ) (e : Box m) : ℂ :=
  phase (freq θ e) (-1)

private theorem coeff_mul_conj (θ : κ → ℝ) (e f : Box m) :
    coeff θ e * conj (coeff θ f) = phase (freq θ f - freq θ e) 1 := by
  unfold coeff phase
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  congr 1
  simp only [mul_neg, mul_one, Complex.ofReal_neg, Complex.ofReal_sub]
  ring

variable [DecidableEq κ]

private theorem freq_of_step (θ : κ → ℝ) (i : κ) {e f : Box m}
    (h : ∀ j, (f j).val = (e j).val + if j = i then 1 else 0) :
    freq θ f = freq θ e + θ i := by
  unfold freq
  rw [← show (∑ j : κ, if j = i then θ j else 0) = θ i by simp, ← sum_add_distrib]
  exact sum_congr rfl fun j _ ↦ by
    rw [h j]
    by_cases hj : j = i <;> simp [hj, add_mul]

private theorem card_lt_mul (i : κ) :
    #{e : Box m | (e i).val < m i} * (m i + 1) = Fintype.card (Box m) * m i := by
  let s (j : κ) : Finset (Fin (m j + 1)) := univ
  have hfilter : #{e : Box m | (e i).val < m i} =
      m i * ∏ j ∈ univ.erase i, (m j + 1) := by
    have hset : (univ.filter fun e : Box m ↦ (e i).val < m i) =
        Fintype.piFinset (Function.update s i (Iio (Fin.last (m i)))) := by
      rw [Fintype.piFinset_update_eq_filter_piFinset_mem s i (subset_univ _)]
      ext e
      simp only [mem_filter, mem_univ, true_and, s, Fintype.piFinset_univ, mem_Iio]
      rfl
    rw [hset, Fintype.card_piFinset]
    calc
      _ = ∏ j, Function.update (fun j ↦ m j + 1) i (m i) j := by
        apply prod_congr rfl
        intro j _
        by_cases hj : j = i
        · subst j
          simp
        · simp [s, Function.update_of_ne hj]
      _ = _ := by rw [prod_update_of_mem (mem_univ i), sdiff_singleton_eq_erase]
  rw [hfilter, Fintype.card_pi]
  simp only [Fintype.card_fin]
  rw [← prod_erase_mul univ (fun j ↦ m j + 1) (mem_univ i)]
  ac_rfl

/-- A shift whose resonances increment exactly coordinate `i` contributes one phase for each
exponent vector below the top of that coordinate. -/
theorem shifted_resonance_sum (u θ : κ → ℝ) (i : κ)
    (hres : ∀ e f : Box m, freq u e - freq u f + u i = 0 ↔
      ∀ j, (f j).val = (e j).val + if j = i then 1 else 0) :
    (∑ e : Box m, ∑ f : Box m,
      if freq u e - freq u f + u i = 0 then coeff θ e * conj (coeff θ f) else 0) =
      (Fintype.card (Box m) : ℂ) * ((m i : ℂ) / (m i + 1)) * phase (θ i) 1 := by
  have hsum (e : Box m) :
      (∑ f : Box m,
        if freq u e - freq u f + u i = 0 then coeff θ e * conj (coeff θ f) else 0) =
        if (e i).val < m i then phase (θ i) 1 else 0 := by
    by_cases he : (e i).val < m i
    · let f : Box m := Function.update e i ⟨(e i).val + 1, Nat.succ_lt_succ he⟩
      have hstep (j : κ) : (f j).val = (e j).val + if j = i then 1 else 0 := by
        by_cases hj : j = i
        · subst j
          simp [f]
        · simp [f, hj]
      rw [ite_eq_left he, sum_eq_single_of_mem f (mem_univ f)]
      · rw [ite_eq_left ((hres e f).2 hstep), coeff_mul_conj, freq_of_step θ i hstep,
          add_sub_cancel_left]
      · intro g _ hgf
        apply ite_eq_right
        intro hg
        exact hgf (funext fun j ↦ Fin.ext (((hres e g).1 hg j).trans (hstep j).symm))
    · rw [ite_eq_right he]
      apply sum_eq_zero
      intro f _
      apply ite_eq_right
      intro hf
      have hfi : (f i).val = (e i).val + 1 := by simpa using (hres e f).1 hf i
      have hlt := (f i).isLt
      rw [hfi] at hlt
      exact he (Nat.lt_of_succ_lt_succ hlt)
  simp_rw [hsum, ← sum_filter]
  rw [sum_const, nsmul_eq_mul]
  have hden : (m i : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m i)
  congr 1
  rw [← mul_div_assoc, eq_div_iff hden]
  exact_mod_cast card_lt_mul (m := m) i

/-- With distinct frequencies, the unshifted resonances are the diagonal pairs. -/
theorem unshifted_resonance_sum (u θ : κ → ℝ)
    (hu : Function.Injective (freq (m := m) u)) :
    (∑ e : Box m, ∑ f : Box m,
      if freq u e - freq u f = 0 then coeff θ e * conj (coeff θ f) else 0) =
      (Fintype.card (Box m) : ℂ) := by
  simp [sub_eq_zero, hu.eq_iff, coeff_mul_conj, phase]

end LegendreConjecture.OrbitResonance

/-- info: 'LegendreConjecture.OrbitResonance.shifted_resonance_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OrbitResonance.shifted_resonance_sum

/-- info: 'LegendreConjecture.OrbitResonance.unshifted_resonance_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OrbitResonance.unshifted_resonance_sum
