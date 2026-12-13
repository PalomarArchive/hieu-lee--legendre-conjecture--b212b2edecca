module

public import LegendreConjecture.IntervalPowers
public import LegendreConjecture.UniformWindows
import all LegendreConjecture.FrequencyMass
import Mathlib.Data.Nat.Sqrt

/-! Prime-power mass in unit logarithmic frequency bins. -/

public section

namespace LegendreConjecture.OneSidedZeros

open PrimePowerFilter Filter Finset Real
open ArithmeticFunction (vonMangoldt vonMangoldt_eq_zero_iff vonMangoldt_le_log vonMangoldt_nonneg)

/-- A uniform count of proper prime powers between successive squares bounds the
composite mass in every unit frequency bin. -/
theorem power_bin_mass (hc : ∀ᶠ k : ℕ in atTop, (properPrimePowers k).card ≤ 2) :
    ∀ᶠ n : ℕ in atTop, ∀ (η : ℝ → ℝ), BumpBounds η → ∀ S ⊆ primeTerms n,
      (∀ m ∈ S, ¬ m.Prime) → ∀ x : ℝ,
        (∑ m ∈ S with x ≤ logOffset n m ∧ logOffset n m ≤ x + 1,
          primeWeight η n m) ≤ 1000 * log n / n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hc
  filter_upwards [eventually_ge_atTop (100 : ℕ), eventually_ge_atTop (2 * N)] with n hn hnN
  intro η hη S hS hnprime x
  have hnR : 100 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hlog : 0 ≤ log (n : ℝ) := log_nonneg (by linarith)
  let I := S.filter (fun m ↦ x ≤ logOffset n m ∧ logOffset n m ≤ x + 1)
  let J := I.filter (fun m ↦ primeWeight η n m ≠ 0)
  have hsum : (∑ m ∈ J, primeWeight η n m) = ∑ m ∈ I, primeWeight η n m := by
    apply sum_subset (filter_subset _ _)
    intro m hm hnot
    by_contra hne
    exact hnot (mem_filter.mpr ⟨hm, hne⟩)
  change (∑ m ∈ I, primeWeight η n m) ≤ _
  rw [← hsum]
  by_cases hj : J.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hj, sum_empty]
    positivity
  have hS' (m : ℕ) (hm : m ∈ J) : m ∈ S := (mem_filter.mp (mem_filter.mp hm).1).1
  have hpos (m : ℕ) (hm : m ∈ J) : 1 ≤ m := (mem_Icc.mp (hS (hS' m hm))).1
  have hsupp (m : ℕ) (hm : m ∈ J) : (n : ℝ) ^ 2 ≤ 4 * m ∧ (m : ℝ) ≤ 8 * (n : ℝ) ^ 2 :=
    support_bounds hη.support hnR (hpos m hm) (mem_filter.mp hm).2
  let a := J.min' hj
  have ha : a ∈ J := min'_mem _ _
  have hax : x ≤ logOffset n a := (mem_filter.mp (mem_filter.mp ha).1).2.1
  have hasq : (a : ℝ) < ((a.sqrt : ℝ) + 1) ^ 2 := by
    exact_mod_cast (Nat.lt_succ_sqrt' a)
  have hnroot : (n : ℝ) ≤ 2 * ((a.sqrt : ℝ) + 1) :=
    (sq_le_sq₀ hn0.le (by positivity)).mp (by nlinarith [(hsupp a ha).1])
  have hNa : N ≤ a.sqrt := by
    apply Nat.le_sqrt'.mpr
    have hnN' : 2 * (N : ℝ) ≤ n := by exact_mod_cast hnN
    have hsq := (sq_le_sq₀ (show 0 ≤ 2 * (N : ℝ) by positivity) hn0.le).mpr hnN'
    exact_mod_cast (show (N : ℝ) ^ 2 ≤ a by nlinarith [(hsupp a ha).1])
  let K := Ico a.sqrt (a.sqrt + 20)
  have hK (m : ℕ) (hm : m ∈ J) : m.sqrt ∈ K := by
    have ham : a ≤ m := min'_le J m hm
    refine mem_Ico.mpr ⟨Nat.sqrt_le_sqrt ham, Nat.sqrt_lt'.mpr ?_⟩
    have hmx : logOffset n m ≤ x + 1 := (mem_filter.mp (mem_filter.mp hm).1).2.2
    have hspan : (m : ℝ) - a ≤ 8 * n := by
      simpa only [div_one] using
        frequency_span hnR (hpos a ha) ham (hsupp m hm).2 hax
          (show logOffset n m ≤ x + 1 / (1 : ℝ) by simpa only [div_one] using hmx)
    exact_mod_cast (show (m : ℝ) < ((a.sqrt : ℝ) + 20) ^ 2 by
      nlinarith [(Nat.cast_nonneg a.sqrt : 0 ≤ (a.sqrt : ℝ))])
  let P (k : ℕ) := insert (k ^ 2) (properPrimePowers k)
  have hcover : J ⊆ K.biUnion P := by
    intro m hm
    refine mem_biUnion.mpr ⟨m.sqrt, hK m hm, ?_⟩
    apply mem_insert.mpr
    rcases (Nat.sqrt_le' m).eq_or_lt with heq | hlt
    · exact Or.inl heq.symm
    · have hpow : IsPrimePow m := by
        by_contra hp
        exact (mem_filter.mp hm).2 (by simp [primeWeight, vonMangoldt_eq_zero_iff.mpr hp])
      exact Or.inr (mem_filter.mpr ⟨mem_Ioo.mpr ⟨hlt, Nat.lt_succ_sqrt' m⟩,
        hnprime m (hS' m hm), hpow⟩)
  have hcard : J.card ≤ 60 := by
    have hcap (k : ℕ) (hk : k ∈ K) : (P k).card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (hN k (hNa.trans (mem_Ico.mp hk).1)) 1)
    exact (card_le_card hcover).trans ((card_biUnion_le_card_mul K P 3 hcap).trans (by
      simp [K, Nat.card_Ico]))
  have hweight (m : ℕ) (hm : m ∈ J) : primeWeight η n m ≤ 6 * log n / n := by
    obtain ⟨hlo, hhi⟩ := hsupp m hm
    have hm0 : 0 < (m : ℝ) := Nat.cast_pos.mpr (hpos m hm)
    have hroot : (n : ℝ) ≤ 2 * sqrt m :=
      (sq_le_sq₀ hn0.le (by positivity)).mp (by nlinarith [Real.sq_sqrt hm0.le])
    have hΛ : vonMangoldt m ≤ 3 * log n := by
      have hcube : (m : ℝ) ≤ (n : ℝ) ^ 3 := hhi.trans (by
        rw [pow_succ' (n : ℝ) 2]
        exact mul_le_mul_of_nonneg_right (by linarith only [hnR]) (sq_nonneg (n : ℝ)))
      exact vonMangoldt_le_log.trans (by
        simpa only [log_pow, Nat.cast_ofNat] using log_le_log hm0 hcube)
    calc
      _ ≤ vonMangoldt m * (2 / n) := by
        unfold primeWeight
        rw [mul_div_assoc]
        apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
        rw [div_le_div_iff₀ (sqrt_pos.2 hm0) hn0]
        exact (mul_le_of_le_one_left hn0.le (hη.le_one _)).trans hroot
      _ ≤ 3 * log n * (2 / n) := mul_le_mul_of_nonneg_right hΛ (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ _ ∈ J, 6 * log n / n := sum_le_sum hweight
    _ = (J.card : ℝ) * (6 * log n / n) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 60 * (6 * log n / n) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hn0.le
      linarith

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.power_bin_mass' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.power_bin_mass
