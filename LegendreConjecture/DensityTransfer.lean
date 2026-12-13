module

public import LegendreConjecture.LinearSieve
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer a short-interval prime bound to the scale of the linear offset. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Real Finset

/-- Bound the mass by disjoint windows starting at the least uncovered point.
`U` bounds the right endpoints of the windows. -/
private theorem greedy_window_bound (S : Finset ℕ) (width : ℕ → ℝ) {w C L U : ℝ}
    (hC : 0 ≤ C) (hLU : L ≤ U) (hL : ∀ p ∈ S, L ≤ (p : ℝ))
    (hwidth : ∀ a ∈ S, 0 ≤ width a ∧ (a : ℝ) + width a ≤ U)
    (hwindow : ∀ a ∈ S, ∀ T ⊆ S,
      (∀ p ∈ T, a ≤ p ∧ (p : ℝ) ≤ a + width a) → (T.card : ℝ) * w ≤ C * width a) :
    (S.card : ℝ) * w ≤ C * (U - L) := by
  classical
  have cover : ∀ T : Finset ℕ, T ⊆ S → ∀ A : ℝ, A ≤ U →
      (∀ p ∈ T, A ≤ (p : ℝ)) → (T.card : ℝ) * w ≤ C * (U - A) := by
    intro T
    induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro hTS A hAU hA
      by_cases hT : T.Nonempty
      swap
      · simpa [not_nonempty_iff_eq_empty.mp hT] using mul_nonneg hC (sub_nonneg.mpr hAU)
      let a := T.min' hT
      have ha : a ∈ T := min'_mem T hT
      obtain ⟨hw0, hwU⟩ := hwidth a (hTS ha)
      let inside : ℕ → Prop := fun p ↦ (p : ℝ) ≤ a + width a
      let first := T.filter inside
      let rest := T.filter (fun p ↦ ¬inside p)
      have hfirst := hwindow a (hTS ha) first ((filter_subset _ _).trans hTS)
        (fun p hp ↦ ⟨min'_le T p (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩)
      have hrest : rest ⊂ T := by
        refine filter_ssubset.mpr ⟨a, ha, not_not_intro ?_⟩
        exact le_add_of_nonneg_right hw0
      have hnext := ih rest hrest (hrest.subset.trans hTS) ((a : ℝ) + width a) hwU
        (fun p hp ↦ (lt_of_not_ge (mem_filter.mp hp).2).le)
      have hcard : (first.card : ℝ) + (rest.card : ℝ) = T.card := by
        exact_mod_cast card_filter_add_card_filter_not (s := T) inside
      calc
        (T.card : ℝ) * w = (first.card : ℝ) * w + (rest.card : ℝ) * w := by
          rw [← hcard, add_mul]
        _ ≤ C * width a + C * (U - ((a : ℝ) + width a)) := add_le_add hfirst hnext
        _ = C * (U - (a : ℝ)) := by ring
        _ ≤ C * (U - A) := mul_le_mul_of_nonneg_left (sub_le_sub_left (hA a ha) U) hC
  exact cover S Subset.rfl L hLU hL

/-- An eventual short-interval bound with exponent below `1/2` supplies the
linear density constant used near the square. -/
theorem linear_density_of_short_intervals {θ : ℝ} (ht : 0 < θ) (ht' : θ < 1 / 2)
    (h : ∀ᶠ a : ℕ in atTop, ∀ T : Finset ℕ,
      (∀ p ∈ T, p.Prime ∧ a ≤ p ∧ (p : ℝ) ≤ a + (a : ℝ) ^ θ) →
      (T.card : ℝ) * log a ≤ (32729 / 10000) * (a : ℝ) ^ θ) :
    LinearDensityBound (3273 / 1000) := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hlog := (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 40000
  have hpow := ((tendsto_rpow_atTop (show 0 < 1 - 2 * θ by linarith)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (1000000000 * (2 : ℝ) ^ θ)
  filter_upwards [eventually_ge_atTop (max N 2), hlog, hpow] with n hn hnlog hnpow
  intro S hS x
  have hn₂ : 2 ≤ n := (le_max_right N 2).trans hn
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (zero_lt_two.trans_le hn₂)
  change (40000 : ℝ) ≤ log n at hnlog
  change 1000000000 * (2 : ℝ) ^ θ ≤ (n : ℝ) ^ (1 - 2 * θ) at hnpow
  have hwidth : (2 * (n : ℝ) ^ 2) ^ θ ≤ (n : ℝ) / 1000000000 := by
    have hsquare : ((n : ℝ) ^ 2) ^ θ = (n : ℝ) ^ (2 * θ) := by
      simpa only [Nat.cast_ofNat] using (rpow_natCast_mul hn0.le 2 θ).symm
    rw [mul_rpow (by norm_num) (sq_nonneg _), hsquare]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000000)).2
    calc
      (2 : ℝ) ^ θ * (n : ℝ) ^ (2 * θ) * 1000000000 =
          (1000000000 * (2 : ℝ) ^ θ) * (n : ℝ) ^ (2 * θ) := by ring
      _ ≤ (n : ℝ) ^ (1 - 2 * θ) * (n : ℝ) ^ (2 * θ) :=
        mul_le_mul_of_nonneg_right hnpow (rpow_nonneg hn0.le _)
      _ = n := by rw [← rpow_add hn0, sub_add_cancel, rpow_one]
  let L := squareCenter n + x * n
  let U := L + (n : ℝ) / 2048 + (n : ℝ) / 1000000000
  let T := S.filter (fun p ↦ x ≤ linearOffset n p ∧ linearOffset n p ≤ x + 1 / 2048)
  have hlower (p : ℕ) (hp : p ∈ T) : L ≤ (p : ℝ) := by
    have hp' := (mem_filter.mp hp).2.1
    change x ≤ ((p : ℝ) - squareCenter n) / n at hp'
    dsimp [L]
    linarith only [(le_div_iff₀ hn0).mp hp']
  have hupper (p : ℕ) (hp : p ∈ T) : (p : ℝ) ≤ L + (n : ℝ) / 2048 := by
    have hp' := (mem_filter.mp hp).2.2
    change ((p : ℝ) - squareCenter n) / n ≤ x + 1 / 2048 at hp'
    dsimp [L]
    linarith only [(div_le_iff₀ hn0).mp hp']
  have hLU : L ≤ U := by
    dsimp [U]
    linarith only [hn0]
  have hmass : (T.card : ℝ) * (2 * log n) ≤ (327295 / 100000) * (U - L) := by
    refine greedy_window_bound T (fun a ↦ (a : ℝ) ^ θ) (by norm_num) hLU hlower ?_ ?_
    · intro a ha
      have ha' : (a : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
        exact_mod_cast (hS a (mem_filter.mp ha).1).2.2
      have hwa := (rpow_le_rpow (Nat.cast_nonneg a) ha' ht.le).trans hwidth
      exact ⟨rpow_nonneg (Nat.cast_nonneg a) _, add_le_add (hupper a ha) hwa⟩
    · intro a ha V hVT hV
      have ha' := (hS a (mem_filter.mp ha).1).2.1
      have hNa : N ≤ a := by
        have hnn : 2 * n ≤ n ^ 2 := by
          simpa [pow_two] using Nat.mul_le_mul_right n hn₂
        exact ((le_max_left N 2).trans hn).trans (by omega)
      have halower : (n : ℝ) ^ 2 / 2 ≤ a := by
        apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
        rw [mul_comm]
        exact_mod_cast ha'
      have hloga := log_le_log (show 0 < (n : ℝ) ^ 2 / 2 by positivity) halower
      rw [log_div (pow_ne_zero _ hn0.ne') (by norm_num), log_pow] at hloga
      simp only [Nat.cast_ofNat] at hloga
      have hlog2 := log_le_sub_one_of_pos (x := 2) (by norm_num)
      have hlogscale : (32729 / 10000) * (2 * log n) ≤ (327295 / 100000) * log a := by
        linarith only [hnlog, hloga, hlog2]
      have hcount := hN a hNa V (fun p hp ↦ ⟨(hS p (mem_filter.mp (hVT hp)).1).1, hV p hp⟩)
      apply (mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 32729 / 10000)).mp
      have hscaled := mul_le_mul_of_nonneg_left hlogscale (Nat.cast_nonneg (α := ℝ) V.card)
      have hcount' := mul_le_mul_of_nonneg_left hcount (by norm_num : (0 : ℝ) ≤ 327295 / 100000)
      linarith only [hscaled, hcount']
  change (∑ _p ∈ T, 2 * log n / n) ≤ (3273 / 1000) / 2048
  rw [sum_const, nsmul_eq_mul, ← mul_div_assoc]
  apply (div_le_iff₀ hn0).2
  dsimp [U] at hmass
  linarith only [hmass, hn0]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.linear_density_of_short_intervals' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.linear_density_of_short_intervals
