module

public import LegendreConjecture.SquareExplicitFormula
import all LegendreConjecture.DyadicCancellation
import LegendreConjecture.CompressedWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The low cutoffs see enough Mangoldt mass in a logarithmically wider interval
at every sufficiently large square center. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Real ExactCosineCriterion

theorem eventually_log_power_le (k : ℕ) {A : ℝ} (ha : 0 < A) :
    ∀ᶠ n : ℕ in atTop, A * (log n)^k ≤ n := by
  have h := (isLittleO_log_rpow_rpow_atTop k (show 0 < (1 : ℝ) by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop)
  filter_upwards [h.def (inv_pos.mpr ha)] with n hn
  simp only [Function.comp_apply, rpow_one, rpow_natCast, norm_eq_abs, abs_pow,
    abs_of_nonneg (log_natCast_nonneg _), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hn
  exact (le_inv_mul_iff₀ ha).mp hn

private theorem low_zero {A H : ℝ} {n : ℕ} (hn : 4 ≤ n)
    (hA : 1 ≤ A) (h : UnitMass (32 * n) A)
    (hH : H = 1000000 * A) (hs : H ≤ n)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (2 * π)) : zeroSignal n (t/H) ≤ 1 / 8 := by
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  have hA0 : 0 < A := by linarith
  have hn' : 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hT : H ≤ height n := by unfold height; linarith
  have hT0 := hH0.trans_le hT
  have ht0 := ht.1
  have ht8 : t ≤ 8 := by linarith [ht.2, pi_lt_four]
  have ht' := (div_le_self ht0 hH1).trans ht.2
  let V := t / H * height n
  have hV : 0 ≤ V := by unfold V; positivity
  have hv : V ≤ 32 * n := by
    refine (mul_le_mul_of_nonneg_right (ht'.trans (by linarith [pi_lt_four] :
      2 * π ≤ 8)) hT0.le).trans ?_
    unfold height
    linarith
  have hC := h.increment hA0.le n 0 V hV hv
  have hz : positiveZeros 0 = ∅ := by
    ext z
    simp only [mem_positiveZeros, Finset.notMem_empty, iff_false]
    exact fun hz ↦ hz.2.1.not_ge hz.2.2
  have hz' : C n 0 = 0 := by
    unfold C
    rw [show (finite_positive_zeta_zeros 0).toFinset = ∅ from hz, Finset.sum_empty]
  rw [hz', sub_zero, sub_zero] at hC
  rw [zeroSignal, zeroSignalThrough_eq_raw n ht', div_le_iff₀ hT0]
  apply (le_abs_self (C n V)).trans (hC.trans ?_)
  have hratio : V * A ≤ 8 * height n / 1000000 := by
    unfold V
    rw [hH]
    field_simp
    linarith
  linarith only [hT,hH,hA,hratio]

theorem broad_mass_above (L : ℝ) (rh : RiemannHypothesis) {η : ℝ → ℝ} (hη : SmoothBump η) :
    ∃ D : ℝ, L ≤ D ∧ 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      let H := D * log n
      1000000 ≤ H ∧ H / 2 ≤ ∑ m ∈ (primeTerms n).filter (fun m ↦ |logOffset n m| ≤ H),
        primeWeight η n m := by
  obtain ⟨B₀,hB₀,h⟩ := eventually_unitMass
  let A := max B₀ L
  have ha : 1 ≤ A := hB₀.trans (le_max_left _ _)
  have hA : ∀ᶠ n : ℕ in atTop, 1 ≤ A * log n ∧ UnitMass (32 * n) (A * log n) := by
    filter_upwards [h] with n hn
    have hu := mul_le_mul_of_nonneg_right (show B₀ ≤ A from le_max_left _ _) (log_natCast_nonneg n)
    exact ⟨hn.1.trans hu, fun S hS x ↦ (hn.2 S hS x).trans hu⟩
  obtain ⟨B,hb,herr⟩ := window_sharp_smooth_error hη
  let D := 1000000 * A
  have hd : 0 < D := by unfold D; linarith
  have hL : L ≤ D := by unfold D; linarith only [ha, show L ≤ A from le_max_right _ _]
  refine ⟨D,hL,hd,?_⟩
  filter_upwards [hA, eventually_ge_atTop (4 : ℕ), eventually_log_power_le 1 hd,
    eventually_log_power_le 2 (show 0 < 100 * D * B by positivity)] with n hn hn4 hs hb'
  let H := D * log n
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hH : H = 1000000 * (A * log n) := by unfold H D; ring
  have hbig : 1000000 ≤ H := by linarith only [hn.1,hH]
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  rw [pow_one] at hs
  refine ⟨hbig,compressed_mass hη.nonneg hH1 ?_⟩
  intro t ht
  have hz := low_zero hn4 hn.1 hn.2 hH hs ht
  obtain ⟨hw,hw1,hw2⟩ := weight_bounds ht.1
  have hwin : t/H ∈ Set.Icc (0 : ℝ) (2*π) :=
    ⟨div_nonneg ht.1 hH0.le, (div_le_self ht.1 hH1).trans ht.2⟩
  have hw' := div_nonneg hw hH0.le
  have he := herr n hn4 (t/H) hwin (weight t/H) hw' ((div_le_self hw hH1).trans hw1)
    (by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hw2 hH0.le)
  rw [smoothResidual_eq_zero hη (localExplicitFormula_of_rh rh hη hn4) hwin,
    sub_zero, sharpResidual_eq η n hwin.2] at he
  have hu : H * (B * log n / n) ≤ 1 / 100 := by
    unfold H
    field_simp
    linarith only [hb']
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he hH0.le).trans hu)
  rw [← mul_assoc, mul_div_cancel₀ _ hH0.ne']
  exact mul_le_mul_of_nonneg_left ((show 3 / 4 - primeSignal η n (t / H) ≤
    1 - primeSignal η n (t / H) - 2 * zeroSignal n (t / H) by linarith only [hz]).trans
      (le_abs_self _)) hw

theorem broad_mass (rh : RiemannHypothesis) {η : ℝ → ℝ} (hη : SmoothBump η) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      let H := D * log n
      1000000 ≤ H ∧ H / 2 ≤ ∑ m ∈ (primeTerms n).filter (fun m ↦ |logOffset n m| ≤ H),
        primeWeight η n m := by
  obtain ⟨D,_,hd,h⟩ := broad_mass_above 0 rh hη
  exact ⟨D,hd,h⟩

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.broad_mass' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.broad_mass
