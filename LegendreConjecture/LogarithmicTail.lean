module

public import LegendreConjecture.ScaledAverage
public import LegendreConjecture.LinearOffset
import LegendreConjecture.ExteriorPenalty
import all LegendreConjecture.CubicTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The omitted tail in a linear window of radius D n log n has exact
inverse-cube logarithmic order. Its sign is essential for the lower bound. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Real Filter Finset

@[expose] noncomputable def localTerms (n : ℕ) (H : ℝ) : Finset ℕ :=
  (primeTerms n).filter fun m ↦ |linearOffset n m| ≤ H

@[expose] noncomputable def localSignal (η : ℝ → ℝ) (n : ℕ) (H : ℝ) : ℝ :=
  ∑ m ∈ localTerms n H, primeWeight η n m * fullKernel (logOffset n m)

theorem eventual_log_window {D : ℝ} (hd : 1 ≤ D) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ log n ∧ 16 ≤ D * log n ∧ 100 * (D * log n) ≤ n := by
  filter_upwards [(tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 16,
    eventually_log_power_le 1 (show 0 < 100 * D by linarith)] with n hn h
  change 16 ≤ log n at hn
  rw [pow_one, mul_assoc] at h
  exact ⟨by linarith, by nlinarith,h⟩

private theorem tail_bound {η : ℝ → ℝ} (hη : SmoothBump η) {n : ℕ} {H R : ℝ}
    (hH : 16 ≤ H) (hn : 100 * H ≤ (n : ℝ))
    (hr : 1000000 * H ≤ R)
    (hbin : ∀ S ⊆ primeTerms n, ∀ x : ℝ, (∑ m ∈ S with
      x ≤ logOffset n m ∧ logOffset n m ≤ x + 1, primeWeight η n m) ≤ 2000)
    (hfine : ∀ S ⊆ primeTerms n, ∀ x : ℝ, (∑ m ∈ S with
      x ≤ logOffset n m ∧ logOffset n m ≤ x + 1 / 1000000,
      primeWeight η n m) ≤ 2000 / 1000000)
    (hmass : R / 2 ≤ ∑ m ∈ primeTerms n with |logOffset n m| ≤ R, primeWeight η n m) :
    let e := localSignal η n H -
      ∑ m ∈ primeTerms n, primeWeight η n m * fullKernel (logOffset n m)
    1 / (1000000000000000 * R ^ 3) ≤ e ∧ e ≤ 102400000 / H ^ 3 := by
  let S := primeTerms n
  let b := primeWeight η n
  let u := logOffset n
  let T := S.filter fun m ↦ ¬ |linearOffset n m| ≤ H
  have hTS : T ⊆ S := filter_subset _ _
  have hb (m : ℕ) (_ : m ∈ S) : 0 ≤ b m := hη.toBumpBounds.weight_nonneg n m
  have control (m : ℕ) (hm : m ∈ S) :=
    linear_offset_control (mem_Icc.mp hm).1 (by linarith : 2 ≤ H) hn
  have hu (m : ℕ) (hm : m ∈ T) : H / 8 < |u m| :=
    lt_of_not_ge fun h ↦ (mem_filter.mp hm).2 ((control m (hTS hm)).1 h)
  have hi : (∑ m ∈ localTerms n H, b m) ≤ (16 * H + 1) * 2000 := by
    have h := band_mass_of_unit_bins S b u (by norm_num : (0:ℝ) ≤ 2000)
      (by linarith : 0 ≤ 16 * H) hb (hbin S (Subset.refl _)) (-8 * H)
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ ↦ hb i (mem_filter.mp hi).1)).trans h
    intro i hi
    obtain ⟨hs,hl⟩ := mem_filter.mp hi
    obtain ⟨h1,h2⟩ := abs_le.mp ((control i hs).2 hl).1
    exact mem_filter.mpr ⟨hs, by unfold u; constructor <;> linarith only [h1,h2]⟩
  have hm : R / 3 ≤ ∑ m ∈ T with |u m| ≤ R, b m := by
    have he := sum_filter_add_sum_filter_not (S.filter fun m ↦ |u m| ≤ R)
      (fun m ↦ |linearOffset n m| ≤ H) b
    rw [filter_comm (fun m ↦ |u m| ≤ R) (fun m ↦ |linearOffset n m| ≤ H),
        filter_comm (fun m ↦ |u m| ≤ R) (fun m ↦ ¬ |linearOffset n m| ≤ H)] at he
    have ht : (∑ m ∈ localTerms n H with |u m| ≤ R, b m) ≤ (16 * H + 1) * 2000 :=
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun m hm _ ↦
        hb m (mem_filter.mp hm).1).trans hi
    change R / 2 ≤ ∑ m ∈ S with |u m| ≤ R, b m at hmass
    unfold T
    unfold localTerms at ht
    unfold S at *
    linarith only [he,ht,hmass,hH,hr]
  have hp := exterior_penalty_of_third T b u (by linarith : 1000000 ≤ R)
    (fun m h ↦ hb m (hTS h)) (hfine T hTS) (hbin T hTS) hm
  have hi0 : (T.filter fun m ↦ |u m| ≤ 1) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro m h
    linarith [hu m h]
  rw [hi0, sum_empty] at hp
  have ht := cubic_tail T b u (by norm_num : (0:ℝ) ≤ 2000) (by linarith : 2 ≤ H/8)
    (fun m h ↦ hb m (hTS h)) hu (hbin T hTS)
  have hs := sum_filter_add_sum_filter_not S (fun m ↦ |linearOffset n m| ≤ H)
    (fun m ↦ b m * fullKernel (u m))
  rw [show 100 * (2000:ℝ) / (H/8)^3 = 102400000 / H^3 by ring] at ht
  dsimp only [localSignal,localTerms]
  dsimp only [T,b,u,S] at hp ht hs
  constructor <;> linarith only [ht, hp, hs]

theorem local_signal_gap (rh : RiemannHypothesis) {η : ℝ → ℝ} (hη : SmoothBump η)
    {D : ℝ} (hd : 1 ≤ D) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let e := localSignal η n (D * log n) - (1 - 2 * cutoffAverage n)
      c / (log n)^3 ≤ e ∧ e ≤ (102400001 / D^3) / (log n)^3 := by
  obtain ⟨R,hr,hr0,hmass⟩ := broad_mass_above (1000000 * D) rh hη
  obtain ⟨A,ha,herr⟩ := kernel_sum_error rh hη
  let c := 1 / (2 * 1000000000000000 * R^3)
  have hc : 0 < c := by unfold c; positivity
  have hd0 : 0 < D := by linarith
  refine ⟨c,hc,?_⟩
  filter_upwards [eventual_log_window hd, hmass, eventually_frequency_mass,
    eventually_ge_atTop (1000000000000 : ℕ),
    eventually_log_power_le 4 (show 0 < 2 * π * A / c by positivity),
    eventually_log_power_le 4 (show 0 < 2 * π * A * D^3 by positivity)]
    with n hs hm hb hn he he'
  have hnR : (1000000000000 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hl : 0 < log n := by linarith [hs.1]
  have ht := tail_bound hη hs.2.1 hs.2.2 (R := R * log n)
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hr hl.le)
    (fun S hS ↦ by
      simpa only [div_one] using hb η hη.le_one hη.support S
        (fun m hm ↦ (mem_Icc.mp (hS hm)).1) 1 le_rfl (by linarith))
    (fun S hS ↦ hb η hη.le_one hη.support S (fun m hm ↦ (mem_Icc.mp (hS hm)).1)
      1000000 (by norm_num) (by norm_num; linarith)) hm.2
  have hsmall : 2 * π * (A * log n / n) ≤ c / (log n)^3 := by
    field_simp at he ⊢
    linarith only [he]
  have hsmall' : 2 * π * (A * log n / n) ≤ (1 / D^3) / (log n)^3 := by
    field_simp at he' ⊢
    linarith only [he']
  have h := abs_le.mp (herr n (by omega))
  have hc' : 1 / (1000000000000000 * (R * log n)^3) = 2 * (c / (log n)^3) := by
    unfold c
    field_simp
  have hd' : 102400000 / (D * log n)^3 + (1 / D^3) / (log n)^3 =
      (102400001 / D^3) / (log n)^3 := by field_simp; ring
  dsimp only at ht ⊢
  constructor
  · linarith only [ht.1, hc', h.2, hsmall]
  · linarith only [ht.2, hd', h.1, hsmall']

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.local_signal_gap' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.local_signal_gap
