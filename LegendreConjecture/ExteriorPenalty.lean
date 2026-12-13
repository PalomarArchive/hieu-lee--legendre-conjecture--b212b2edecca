module

public import LegendreConjecture.OneSidedZeros
import LegendreConjecture.ExteriorKernel
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A mass bound for the strictly negative contribution outside the unit window. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Finset

/-- Local mass bounds force a quantitative loss from the terms outside the unit window. -/
theorem exterior_penalty_of_third {ι : Type*} (S : Finset ι) (b u : ι → ℝ) {H : ℝ}
    (hH : 1000000 ≤ H) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hbin : ∀ x : ℝ, (∑ i ∈ S with x ≤ u i ∧ u i ≤ x + 1 / 1000000, b i) ≤ 2000 / 1000000)
    (hunit : ∀ x : ℝ, (∑ i ∈ S with x ≤ u i ∧ u i ≤ x + 1, b i) ≤ 2000)
    (hmass : H / 3 ≤ ∑ i ∈ S with |u i| ≤ H, b i) :
    (∑ i ∈ S, b i * fullKernel (u i)) + 1 / (1000000000000000 * H ^ 3) ≤
      ∑ i ∈ S with |u i| ≤ 1, b i * fullKernel (u i) := by
  classical
  have hHpos : 0 < H := lt_of_lt_of_le (by norm_num) hH
  have mass_mono {A B : Finset ι} (hAB : A ⊆ B) (hBS : B ⊆ S) :
      (∑ i ∈ A, b i) ≤ ∑ i ∈ B, b i :=
    sum_le_sum_of_subset_of_nonneg hAB fun i hi _ ↦ hb i (hBS hi)
  have mass_cover {A B C : Finset ι} (hAS : A ⊆ S) (hBS : B ⊆ S) (hC : C ⊆ A ∪ B) :
      (∑ i ∈ C, b i) ≤ (∑ i ∈ A, b i) + ∑ i ∈ B, b i := by
    have h := mass_mono hC (union_subset hAS hBS)
    have hn := sum_nonneg (s := A ∩ B) (fun i hi ↦ hb i (hAS (mem_inter.mp hi).1))
    linarith only [h, hn, sum_union_inter (s₁ := A) (s₂ := B) (f := b)]
  let inner := S.filter fun i ↦ |u i| ≤ 1
  let left := S.filter fun i ↦ -1 ≤ u i ∧ u i ≤ -1 + 1
  let right := S.filter fun i ↦ 0 ≤ u i ∧ u i ≤ 0 + 1
  have hinner : (∑ i ∈ inner, b i) ≤ 4000 := by
    have hcover : inner ⊆ left ∪ right := by
      intro i hi
      obtain ⟨hiS, hi⟩ := mem_filter.mp hi
      obtain ⟨hlo, hhi⟩ := abs_le.mp hi
      rcases le_total (u i) 0 with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hiS, hlo, by simpa using h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hiS, h, by simpa using hhi⟩)
    linarith only [mass_cover (filter_subset _ S) (filter_subset _ S) hcover, hunit (-1), hunit 0]
  let n : ℤ := ⌈H⌉
  let K := Icc (-n - 1) (n + 1)
  let near (k : ℤ) := S.filter fun i ↦ |u i - (k : ℝ)| < 1 / 2000000
  have hnH : H ≤ (n : ℝ) := Int.le_ceil H
  have hn : 0 ≤ n := by exact_mod_cast hHpos.le.trans hnH
  have hcard : (K.card : ℝ) ≤ 2 * H + 5 := by
    have hcardZ : (K.card : ℤ) = 2 * n + 3 := by
      dsimp [K]
      rw [Int.card_Icc_of_le _ _ (by omega : -n - 1 ≤ n + 1 + 1)]
      omega
    have hcardR : (K.card : ℝ) = 2 * (n : ℝ) + 3 := by exact_mod_cast hcardZ
    have hn' : (n : ℝ) < H + 1 := Int.ceil_lt_add_one H
    linarith only [hcardR, hn']
  have hnearS : K.biUnion near ⊆ S := by
    intro i hi
    obtain ⟨k, _, hik⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hik).1
  have hnear : (∑ i ∈ K.biUnion near, b i) ≤ (2 * H + 5) * (2000 / 1000000) := by
    have hround {k : ℤ} {i : ι} (hi : i ∈ near k) : ⌊u i + 1 / 2⌋ = k := by
      obtain ⟨hlo, hhi⟩ := abs_lt.mp (mem_filter.mp hi).2
      exact Int.floor_eq_iff.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩
    have hdisjoint : Set.PairwiseDisjoint (↑K) near := by
      intro k _ l _ hkl
      exact disjoint_left.mpr fun _ hik hil ↦ hkl ((hround hik).symm.trans (hround hil))
    have hbin' (k : ℤ) : (∑ i ∈ near k, b i) ≤ 2000 / 1000000 := by
      refine (mass_mono ?_ (filter_subset _ S)).trans (hbin ((k : ℝ) - 1 / 2000000))
      intro i hi
      obtain ⟨hiS, hi⟩ := mem_filter.mp hi
      obtain ⟨hlo, hhi⟩ := abs_lt.mp hi
      exact mem_filter.mpr ⟨hiS, by linarith only [hlo], by linarith only [hhi]⟩
    rw [sum_biUnion hdisjoint]
    calc
      _ ≤ ∑ _ ∈ K, (2000 / 1000000 : ℝ) := sum_le_sum fun k _ ↦ hbin' k
      _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by norm_num)
  let truncated := S.filter fun i ↦ |u i| ≤ H
  let good := truncated.filter fun i ↦ 1 < |u i| ∧ ∀ k : ℤ, 1 / 2000000 ≤ |u i - k|
  have hgTruncated : good ⊆ truncated := filter_subset _ _
  have hbad : (∑ i ∈ truncated \ good, b i) ≤ 4000 + (2 * H + 5) * (2000 / 1000000) := by
    refine (mass_cover (filter_subset _ S) hnearS ?_).trans (add_le_add hinner hnear)
    intro i hi
    obtain ⟨hiTruncated, hiNotGood⟩ := mem_sdiff.mp hi
    obtain ⟨hiS, hiH⟩ := mem_filter.mp hiTruncated
    by_cases hiInner : |u i| ≤ 1
    · exact mem_union_left _ (mem_filter.mpr ⟨hiS, hiInner⟩)
    have hfar : ¬ ∀ k : ℤ, 1 / 2000000 ≤ |u i - k| := fun h ↦
      hiNotGood (mem_filter.mpr ⟨hiTruncated, lt_of_not_ge hiInner, h⟩)
    obtain ⟨k, hk⟩ : ∃ k : ℤ, |u i - k| < 1 / 2000000 := by
      simpa only [not_forall, not_le] using hfar
    obtain ⟨hlo, hhi⟩ := abs_le.mp hiH
    obtain ⟨hklo, hkhi⟩ := abs_lt.mp hk
    have hkle : (-(n : ℝ) - 1) ≤ (k : ℝ) := by linarith only [hhi, hlo, hklo, hkhi, hnH]
    have hlek : (k : ℝ) ≤ (n : ℝ) + 1 := by linarith only [hhi, hlo, hklo, hkhi, hnH]
    exact mem_union_right _ (mem_biUnion.mpr ⟨k,
      mem_Icc.mpr ⟨by exact_mod_cast hkle, by exact_mod_cast hlek⟩, mem_filter.mpr ⟨hiS, hk⟩⟩)
  have hgood : H / 4 ≤ ∑ i ∈ good, b i := by
    have htruncated : H / 3 ≤ ∑ i ∈ truncated, b i := hmass
    linarith only [hH, htruncated, hbad, sum_sdiff (f := b) hgTruncated]
  let penalty : ℝ := 1 / (100000000000000 * H ^ 4)
  have hpenalty : 0 ≤ penalty := by dsimp [penalty]; positivity
  have hgOuter : good ⊆ S \ inner := by
    intro i hi
    obtain ⟨hiTruncated, hiExterior, _⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨(mem_filter.mp hiTruncated).1,
      fun h ↦ hiExterior.not_ge (mem_filter.mp h).2⟩
  have hweighted : (∑ i ∈ S \ inner, b i * fullKernel (u i)) ≤ (H / 4) * -penalty := by
    calc
      _ ≤ ∑ i ∈ good, b i * fullKernel (u i) := by
        refine sum_le_sum_of_subset_of_nonpos hgOuter fun i hi _ ↦ ?_
        obtain ⟨hiS, hiOuter⟩ := mem_sdiff.mp hi
        exact mul_nonpos_of_nonneg_of_nonpos (hb i hiS)
          (fullKernel_nonpos (lt_of_not_ge fun h ↦ hiOuter (mem_filter.mpr ⟨hiS, h⟩)))
      _ ≤ ∑ i ∈ good, b i * -penalty := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hiTruncated, hiExterior, hiFar⟩ := mem_filter.mp hi
        obtain ⟨hiS, hiH⟩ := mem_filter.mp hiTruncated
        exact mul_le_mul_of_nonneg_left (exterior_kernel_le hiExterior hiH hiFar) (hb i hiS)
      _ = (∑ i ∈ good, b i) * -penalty := sum_mul .. |>.symm
      _ ≤ _ := mul_le_mul_of_nonpos_right hgood (neg_nonpos.mpr hpenalty)
  have hmargin : 1 / (1000000000000000 * H ^ 3) ≤ (H / 4) * penalty := by
    apply (div_le_iff₀ (show 0 < 1000000000000000 * H ^ 3 by positivity)).2
    dsimp [penalty]
    calc
      (1 : ℝ) ≤ 5 / 2 := by norm_num
      _ = _ := by
        field_simp [hHpos.ne']
        ring
  have hsplit := sum_sdiff (f := fun i ↦ b i * fullKernel (u i))
    (show inner ⊆ S from filter_subset _ _)
  change (∑ i ∈ S, b i * fullKernel (u i)) + 1 / (1000000000000000 * H ^ 3) ≤
    ∑ i ∈ inner, b i * fullKernel (u i)
  linarith only [hweighted, hmargin, hsplit]

theorem exterior_penalty {ι : Type*} (S : Finset ι) (b u : ι → ℝ) {H : ℝ}
    (hH : 1000000 ≤ H) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hbin : ∀ x : ℝ, (∑ i ∈ S with x ≤ u i ∧ u i ≤ x + 1 / 1000000, b i) ≤ 2000 / 1000000)
    (hunit : ∀ x : ℝ, (∑ i ∈ S with x ≤ u i ∧ u i ≤ x + 1, b i) ≤ 2000)
    (hmass : H / 2 ≤ ∑ i ∈ S with |u i| ≤ H, b i) :
    (∑ i ∈ S, b i * fullKernel (u i)) + 1 / (1000000000000000 * H ^ 3) ≤
      ∑ i ∈ S with |u i| ≤ 1, b i * fullKernel (u i) := by
  exact exterior_penalty_of_third S b u hH hb hbin hunit (by linarith only [hH,hmass])

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.exterior_penalty' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.exterior_penalty
