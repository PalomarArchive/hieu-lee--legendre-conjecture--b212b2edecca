module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-! The conversion from separated values of a Dirichlet polynomial to Lebesgue
measure of a simultaneous level set. The published large-value theorems are
stated as bounds on finite sets of ordinates. -/

@[expose] public section

namespace LegendreConjecture.GapLargeValues

open Finset MeasureTheory Set

/-- A bounded level set has measure at most twice the maximum cardinality of a
one-separated sample. Taking one point from each occupied unit cell and splitting
the cells by parity preserves separation, even for points at cell endpoints. -/
theorem measure_le_two_of_separated_bound {E : Set ℝ} {T R : ℝ}
    (hE : E ⊆ Icc 0 T)
    (hbound : ∀ S : Finset ℝ, (↑S : Set ℝ) ⊆ E →
      (↑S : Set ℝ).Pairwise (fun u v ↦ 1 ≤ |u - v|) → (S.card : ℝ) ≤ R) :
    volume.real E ≤ 2 * R := by
  classical
  let I (n : ℕ) : Set ℝ := Ico (n : ℝ) ((n : ℝ) + 1)
  let bins := (range (⌊T⌋₊ + 1)).filter fun n ↦ ∃ y ∈ E, y ∈ I n
  have hcover : E ⊆ ⋃ n ∈ bins, I n := by
    intro y hy
    obtain ⟨hlo, hup⟩ := hE hy
    have hi : y ∈ I ⌊y⌋₊ := ⟨Nat.floor_le hlo, Nat.lt_floor_add_one y⟩
    have hm : ⌊y⌋₊ ∈ bins :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hup)), y, hy, hi⟩
    exact mem_iUnion.mpr ⟨⌊y⌋₊, mem_iUnion.mpr ⟨hm, hi⟩⟩
  have hfinite : volume (⋃ n ∈ bins, I n) ≠ ⊤ :=
    ((measure_biUnion_finset_le bins I).trans_lt
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_Ico_lt_top)).ne
  have hmeasure : volume.real E ≤ (bins.card : ℝ) := by
    calc
      _ ≤ volume.real (⋃ n ∈ bins, I n) := measureReal_mono hcover hfinite
      _ ≤ ∑ n ∈ bins, volume.real (I n) := measureReal_biUnion_finset_le bins I
      _ = _ := by simp [I, Real.volume_real_Ico]
  have hex (n : bins) : ∃ y ∈ E, y ∈ I n.val := (mem_filter.mp n.property).2
  choose sample he hi using hex
  have hordered {n m : bins} (hnm : n.val < m.val) : sample n < sample m := by
    have hn : (n.val : ℝ) + 1 ≤ m.val := by exact_mod_cast Nat.succ_le_of_lt hnm
    exact (hi n).2.trans_le (hn.trans (hi m).1)
  have hinj : Function.Injective sample := by
    intro n m h
    apply Subtype.ext
    by_contra hne
    exact (lt_or_gt_of_ne hne).elim (fun hlt ↦ (hordered hlt).ne h)
      (fun hlt ↦ (hordered hlt).ne h.symm)
  have hparity (s : Finset bins)
      (hs : ∀ n ∈ s, ∀ m ∈ s, n.val % 2 = m.val % 2) : (s.card : ℝ) ≤ R := by
    have hsep {n m : bins} (hp : n.val % 2 = m.val % 2) (hlt : n.val < m.val) :
        1 ≤ sample m - sample n := by
      have h₂ : n.val + 2 ≤ m.val := by omega
      have h₂' : (n.val : ℝ) + 2 ≤ m.val := by exact_mod_cast h₂
      linarith [(hi n).2, (hi m).1]
    have hS : (↑(s.image sample) : Set ℝ) ⊆ E := by
      intro y hy
      obtain ⟨n, _, rfl⟩ := mem_image.mp hy
      exact he n
    have hP : (↑(s.image sample) : Set ℝ).Pairwise (fun u v ↦ 1 ≤ |u - v|) := by
      intro u hu v hv huv
      obtain ⟨n, hn, rfl⟩ := mem_image.mp hu
      obtain ⟨m, hm, rfl⟩ := mem_image.mp hv
      have hne : n.val ≠ m.val := fun h ↦ huv (congrArg sample (Subtype.ext h))
      have hp := hs n hn m hm
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · rw [abs_sub_comm]
        exact (hsep hp hlt).trans (le_abs_self _)
      · exact (hsep hp.symm hlt).trans (le_abs_self _)
    simpa only [card_image_of_injective _ hinj] using hbound (s.image sample) hS hP
  have heven := hparity (bins.attach.filter fun n ↦ n.val % 2 = 0) (by
    intro n hn m hm
    exact (mem_filter.mp hn).2.trans (mem_filter.mp hm).2.symm)
  have hodd := hparity (bins.attach.filter fun n ↦ ¬ n.val % 2 = 0) (by
    intro n hn m hm
    have hp := (mem_filter.mp hn).2
    have hq := (mem_filter.mp hm).2
    omega)
  have hcard := card_filter_add_card_filter_not (s := bins.attach) (fun n ↦ n.val % 2 = 0)
  rw [card_attach] at hcard
  have hsum : ((bins.attach.filter fun n ↦ n.val % 2 = 0).card : ℝ) +
      ((bins.attach.filter fun n ↦ ¬ n.val % 2 = 0).card : ℝ) = bins.card := by
    exact_mod_cast hcard
  linarith

/-- A Dirichlet polynomial on the imaginary axis, with the `n^(it)` sign convention. -/
noncomputable def dirichletPolynomial (N : ℕ) (b : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc N (2 * N), b n * Complex.exp (Complex.I * (t * Real.log n : ℝ))

/-- Large values in a simultaneous level set yield the same measure bound even if the
set is further restricted by other factors. -/
theorem measure_le_dirichlet_level {N : ℕ} {b : ℕ → ℂ} {V T R : ℝ} {E : Set ℝ}
    (hE : E ⊆ Icc 0 T) (hlevel : ∀ t ∈ E, V ≤ ‖dirichletPolynomial N b t‖)
    (hbound : ∀ S : Finset ℝ, (↑S : Set ℝ) ⊆ Icc 0 T →
      (↑S : Set ℝ).Pairwise (fun u v ↦ 1 ≤ |u - v|) →
      (∀ t ∈ S, V ≤ ‖dirichletPolynomial N b t‖) → (S.card : ℝ) ≤ R) :
    volume.real E ≤ 2 * R :=
  measure_le_two_of_separated_bound hE fun S hS hsep ↦
    hbound S (hS.trans hE) hsep (fun t ht ↦ hlevel t (hS ht))

/-- The finite separated-value estimate of Guth–Maynard, Theorem 1.1
(arXiv:2405.20552v2), with the `T^ε` loss explicit. -/
def GuthMaynardLargeValues : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (N : ℕ) (T V : ℝ) (b : ℕ → ℂ) (S : Finset ℝ),
      1 ≤ N → 1 ≤ T → 0 < V → (∀ n, ‖b n‖ ≤ 1) →
      (↑S : Set ℝ) ⊆ Icc 0 T → (↑S : Set ℝ).Pairwise (fun u v ↦ 1 ≤ |u - v|) →
      (∀ t ∈ S, V ≤ ‖dirichletPolynomial N b t‖) →
      (S.card : ℝ) ≤ C * T ^ ε *
        ((N : ℝ) ^ 2 / V ^ 2 + (N : ℝ) ^ (18 / 5 : ℝ) / V ^ 4 +
          T * (N : ℝ) ^ (12 / 5 : ℝ) / V ^ 4)

private theorem dirichletPolynomial_div (N : ℕ) (b : ℕ → ℂ) (t : ℝ) (B : ℂ) :
    dirichletPolynomial N (fun n ↦ b n / B) t = dirichletPolynomial N b t / B := by
  simp only [dirichletPolynomial, div_eq_mul_inv, Finset.sum_mul]
  exact sum_congr rfl fun _ _ ↦ mul_right_comm _ _ _

/-- The Guth–Maynard bound for a continuous level set, after normalizing any
coefficient bound `B > 0` and using the threshold `V / B`. -/
theorem guthMaynard_level_measure (hgm : GuthMaynardLargeValues) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (T V B : ℝ) (b : ℕ → ℂ) (E : Set ℝ),
      1 ≤ N → 1 ≤ T → 0 < V → 0 < B → (∀ n, ‖b n‖ ≤ B) → E ⊆ Icc 0 T →
      (∀ t ∈ E, V ≤ ‖dirichletPolynomial N b t‖) →
      volume.real E ≤ C * T ^ ε *
        ((N : ℝ) ^ 2 / (V / B) ^ 2 + (N : ℝ) ^ (18 / 5 : ℝ) / (V / B) ^ 4 +
          T * (N : ℝ) ^ (12 / 5 : ℝ) / (V / B) ^ 4) := by
  obtain ⟨C, hC, h⟩ := hgm ε hε
  refine ⟨2 * C, by positivity, ?_⟩
  intro N T V B b E hN hT hV hB hb hE hlevel
  let c := fun n ↦ b n / (B : ℂ)
  have hBnorm : ‖(B : ℂ)‖ = B := by rw [Complex.norm_real, Real.norm_of_nonneg hB.le]
  have hc (n : ℕ) : ‖c n‖ ≤ 1 := by
    change ‖b n / (B : ℂ)‖ ≤ 1
    rw [norm_div, hBnorm, div_le_iff₀ hB, one_mul]
    exact hb n
  have hlevel' : ∀ t ∈ E, V / B ≤ ‖dirichletPolynomial N c t‖ := by
    intro t ht
    change V / B ≤ ‖dirichletPolynomial N (fun n ↦ b n / (B : ℂ)) t‖
    rw [dirichletPolynomial_div, norm_div, hBnorm]
    exact div_le_div_of_nonneg_right (hlevel t ht) hB.le
  rw [mul_assoc, mul_assoc]
  exact measure_le_dirichlet_level hE hlevel' fun S hS hsep hl ↦
    (h N T (V / B) c S hN hT (div_pos hV hB) hc hS hsep hl).trans_eq (by ring)

/-- A uniform signed integral bound controls the number of large real comparison
errors. In the Perron application, `f m` is the real part of the integrand for anchor
`m`, and the signed sum is the integrand with the sparse anchor polynomial. -/
theorem card_mul_threshold_le_of_signed_integral {ι : Type*} (s : Finset ι)
    {D : Set ℝ} {f : ι → ℝ → ℝ} {V R : ℝ}
    (hi : ∀ i ∈ s, IntegrableOn (f i) D)
    (hlarge : ∀ i ∈ s, V ≤ |∫ t in D, f i t|)
    (hbound : ∀ c : ι → ℝ, (∀ i ∈ s, |c i| = 1) →
      (∫ t in D, ∑ i ∈ s, c i * f i t) ≤ R) :
    (s.card : ℝ) * V ≤ R := by
  let c (i : ι) : ℝ := if 0 ≤ ∫ t in D, f i t then 1 else -1
  have hc (i : ι) : |c i| = 1 := by
    unfold c
    split <;> norm_num
  have hsign (i : ι) : c i * (∫ t in D, f i t) = |∫ t in D, f i t| := by
    unfold c
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  have hs : ∀ i ∈ s, IntegrableOn (fun t ↦ c i * f i t) D :=
    fun i his ↦ (hi i his).const_mul (c i)
  calc
    (s.card : ℝ) * V = ∑ _i ∈ s, V := by simp
    _ ≤ ∑ i ∈ s, |∫ t in D, f i t| := sum_le_sum hlarge
    _ = ∫ t in D, ∑ i ∈ s, c i * f i t := by
      rw [integral_finsetSum s hs]
      simp only [integral_const_mul, hsign]
    _ ≤ R := hbound c fun i _ ↦ hc i

end LegendreConjecture.GapLargeValues

end

/-- info: 'LegendreConjecture.GapLargeValues.guthMaynard_level_measure' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.GapLargeValues.guthMaynard_level_measure

/-- info: 'LegendreConjecture.GapLargeValues.card_mul_threshold_le_of_signed_integral' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.GapLargeValues.card_mul_threshold_le_of_signed_integral
