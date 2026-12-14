module

public import LegendreConjecture.IwaniecBins
public import LegendreConjecture.PointwiseAverage
public import Mathlib.Order.LiminfLimsup
import all LegendreConjecture.PointwiseAverage
import all LegendreConjecture.FullKernelMass
import all LegendreConjecture.KernelMass
import all LegendreConjecture.SineDomination
import LegendreConjecture.KernelContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The limiting exterior bound on the linear prime-offset scale. -/

public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Filter Finset MeasureTheory Real

/-- The one-sided exterior mass `I` of the full kernel. -/
@[expose] def fullKernelExteriorMass : ℝ :=
  ∫ x : ℝ in Set.Ioi 1, -fullKernel x

/-- The positive part of the negated kernel on both exterior components has mass `2 * I`. -/
theorem fullKernel_exterior_eq_twice_mass :
    (∫ x : ℝ in {x : ℝ | 1 < |x|}, max (-fullKernel x) 0) = 2 * fullKernelExteriorMass := by
  have hE : {x : ℝ | 1 < |x|} = Set.Ioi 1 ∪ Set.Iio (-1) := by
    ext x
    change 1 < |x| ↔ 1 < x ∨ x < -1
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
      constructor
      · exact Or.inl
      · rintro (h | h) <;> linarith
    · rw [abs_of_neg (lt_of_not_ge hx)]
      constructor
      · exact fun h ↦ Or.inr (by linarith)
      · rintro (h | h) <;> linarith
  rw [setIntegral_congr_fun (measurableSet_lt measurable_const continuous_abs.measurable)
    (g := fun x ↦ -fullKernel x) (fun x hx ↦ max_eq_left (neg_nonneg.mpr (fullKernel_nonpos hx)))]
  have hneg : (∫ x : ℝ in Set.Iio (-1), -fullKernel x) = fullKernelExteriorMass := by
    rw [← integral_Iic_eq_integral_Iio]
    simpa only [fullKernel_even, fullKernelExteriorMass] using
      (integral_comp_neg_Ioi (f := fun x ↦ -fullKernel x) 1).symm
  have hf : Integrable (fun x ↦ -fullKernel x) := fullKernel_integrable.neg
  rw [hE, setIntegral_union (Set.Ioi_disjoint_Iio_of_le (show (-1 : ℝ) ≤ 1 by norm_num))
    measurableSet_Iio hf.integrableOn hf.integrableOn, hneg]
  exact (two_mul _).symm

private theorem iwaniec_linear_exterior (hi : IwaniecShortIntervals) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ (n : ℝ)^2 / 2 ≤ p ∧ (p : ℝ) ≤ 2 * (n : ℝ)^2) →
      (∀ p ∈ S, 1 < |linearOffset n p|) →
      (∑ p ∈ S, 2 * log n / n * (-fullKernel (linearOffset n p))) ≤
        2 * (36 / 11) * fullKernelExteriorMass + ε := by
  let f : ℝ → ℝ := fun x ↦ -fullKernel x / 100
  let I := ∫ x : ℝ in {x : ℝ | 1 < |x|}, max (f x) 0
  have hI : 0 ≤ I := integral_nonneg (fun _ ↦ le_max_right _ _)
  have hIeq : I = 2 * fullKernelExteriorMass / 100 := by
    rw [← fullKernel_exterior_eq_twice_mass, ← integral_div]
    apply setIntegral_congr_fun (measurableSet_lt measurable_const continuous_abs.measurable)
    intro x hx
    have h : 0 ≤ -fullKernel x := neg_nonneg.mpr (fullKernel_nonpos hx)
    simp only [f, max_eq_left h, max_eq_left (div_nonneg h (by norm_num : (0 : ℝ) ≤ 100))]
  have hf : Integrable f := fullKernel_integrable.neg.div_const 100
  have hl (x y : ℝ) : |f x - f y| ≤ 4 * |x - y| := by
    change |(-fullKernel x) / 100 - (-fullKernel y) / 100| ≤ _
    rw [← sub_div, neg_sub_neg, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 100)]
    rw [abs_sub_comm (fullKernel y) (fullKernel x)]
    apply (div_le_iff₀ (show (0 : ℝ) < 100 by norm_num)).mpr
    linarith only [fullKernel_lipschitz x y, abs_nonneg (x - y)]
  have ht (x : ℝ) (hx : 2 ≤ |x|) : |f x| ≤ 2 / |x| ^ 2 := by
    have hu : 1 < |x| := (by norm_num : (1 : ℝ) < 2).trans_le hx
    change |(-fullKernel x) / 100| ≤ _
    rw [abs_div, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 100), sq_abs]
    refine (div_le_div_of_nonneg_right (abs_fullKernel_le_decay hu) (by norm_num)).trans ?_
    have hx0 : 0 < x ^ 2 := sq_pos_of_ne_zero (abs_pos.mp ((by norm_num : (0 : ℝ) < 1).trans hu))
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (by norm_num) hx0.le
  let e := ε / 100
  have he' : 0 < e := by dsimp [e]; positivity
  let D := 2 + 144 / e
  have hD : 2 ≤ D := le_add_of_nonneg_right (by positivity)
  have hD0 : 0 < D := by linarith
  let M := (36 / 11 : ℝ) * (2 * D) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let w := e / (12 * M)
  have hw : 0 < w := by dsimp [w]; positivity
  let δ := e / (3 * (I + 1))
  have hI1 : 0 < I + 1 := by positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have htail_budget : 12 * 4 / D ≤ e / 3 := by
    apply (div_le_iff₀ hD0).mpr
    have hmul := (div_le_iff₀ he').mp (show 144 / e ≤ D by dsimp [D]; linarith)
    nlinarith only [hmul]
  have hw_budget : 4 * w * M = e / 3 := by dsimp [w]; field_simp [hM.ne']; ring
  have hδ_budget : δ * I ≤ e / 3 := calc
    _ ≤ δ * (I + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    _ = _ := by dsimp [δ]; field_simp [hI1.ne']
  filter_upwards [iwaniec_linear_bins hi zero_lt_one (show (0 : ℝ) < 1/2 by norm_num),
    iwaniec_linear_bins hi (show 0 < 2 * D by positivity) (by norm_num : (0 : ℝ) < 1),
    iwaniec_linear_bins hi hw (mul_pos hδ hw)] with n hunits hwindow hbin
  intro S hS hu
  let u := linearOffset n
  let b : ℝ := 2 * log n / n
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hmass (V : Finset ℕ) (hV : V ⊆ S) (a x : ℝ) {bnd : ℝ}
      (hx : ∀ p ∈ V, x ≤ u p ∧ u p ≤ x + a)
      (h : ∀ W : Finset ℕ, ∀ y : ℝ, (∀ p ∈ W, p.Prime ∧ (n : ℝ)^2 / 2 ≤ p ∧
        (p : ℝ) ≤ 2 * (n : ℝ)^2 ∧ y ≤ u p ∧ u p ≤ y + a) → (W.card : ℝ) * b ≤ bnd)
      : (∑ _p ∈ V, b) ≤ bnd := by
    rw [sum_const, nsmul_eq_mul]
    exact h V x fun p hp ↦ ⟨(hS p (hV hp)).1, (hS p (hV hp)).2.1, (hS p (hV hp)).2.2, hx p hp⟩
  let T := S.filter fun p ↦ |u p| ≤ D
  let U := S.filter fun p ↦ ¬ |u p| ≤ D
  have hT : T ⊆ S := filter_subset _ _
  have hU : U ⊆ S := filter_subset _ _
  have hTmass : (∑ _p ∈ T, b) ≤ M :=
    hmass T hT (2 * D) (-D) (fun p hp ↦ by
      obtain ⟨hlo, hhi⟩ := abs_le.mp (mem_filter.mp hp).2
      exact ⟨hlo, by linarith only [hhi]⟩) hwindow
  have hTbound :
      (∑ p ∈ T, b * f (u p)) ≤ (36 / 11 + δ) * I + 4 * w * M := by
    have h := exterior_smoothing T (fun _ ↦ b) u hf hl (fun _ _ ↦ hb)
      (fun p hp ↦ hu p (hT hp)) hw
      (C := 36 / 11 * w + δ * w) (fun V hV x hx ↦ hmass V (hV.trans hT) w x hx hbin)
    rw [← add_mul, mul_div_cancel_right₀ _ hw.ne'] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hTmass (by positivity)))
  have hUbound : (∑ p ∈ U, b * f (u p)) ≤ e / 3 := by
    apply (quadratic_tail_of_unit_bins U (fun _ ↦ b) u (B := 4) (by norm_num)
      hD (fun _ _ ↦ hb) (fun p hp ↦ lt_of_not_ge (mem_filter.mp hp).2) ?_ ht).trans htail_budget
    intro x
    let V := U.filter fun p ↦ x ≤ u p ∧ u p ≤ x + 1
    exact (hmass V ((filter_subset _ _).trans hU) 1 x
      (fun _ hp ↦ (mem_filter.mp hp).2) hunits).trans (by norm_num)
  have h : (∑ p ∈ S, b * f (u p)) ≤ (36 / 11) * I + e := by
    rw [← sum_filter_add_sum_filter_not S (fun p ↦ |u p| ≤ D)]
    linarith only [hTbound, hUbound, hδ_budget, hw_budget,
      show (36 / 11 + δ) * I = (36 / 11) * I + δ * I by ring]
  simp only [f, ← mul_div_assoc, ← sum_div, hIeq, e] at h
  change (∑ p ∈ S, b * (-fullKernel (u p))) ≤ _
  linarith only [h]

/-- Under RH and the Iwaniec short-interval input, the limiting exterior estimate
gives an eventual upper bound with any prescribed positive slack. -/
theorem pointwise_average_iwaniec (rh : RiemannHypothesis) (hi : IwaniecShortIntervals)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, cutoffAverage n + centralPrimeMass n ≤
      1 / 2 + (36 / 11) * fullKernelExteriorMass + ε := by
  obtain ⟨_, _, hgap⟩ := local_score_gap rh (D := 1) le_rfl
  filter_upwards [hgap, eventual_log_window (D := 1) le_rfl, eventually_ge_atTop (1 : ℕ),
    iwaniec_linear_exterior hi he,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (102400002 / ε)]
    with n hgap hw hn hbound hlog
  simp only [one_mul] at hw hgap
  have hH : 2 ≤ log n := by linarith [hw.2.1]
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast hn
  let P := (localTerms n (log n)).filter Nat.Prime
  let S := P.filter fun p ↦ ¬ |linearOffset n p| ≤ 1
  have hmem : P.filter (fun p ↦ |linearOffset n p| ≤ 1) = primesBetweenSquares n := by
    ext p
    rw [mem_filter, mem_primesBetweenSquares, (linear_inside hn).1]
    constructor
    · exact fun h ↦ ⟨h.2, (mem_filter.mp h.1).2⟩
    · rintro ⟨hi, hp⟩
      have h := (linear_inside hn).1.mpr hi
      rw [linearOffset, abs_div, abs_of_pos hn0, div_le_iff₀ hn0, one_mul] at h
      exact ⟨mem_filter.mpr ⟨(mem_localTerms hH hw.2.2).mpr
        ⟨hp.pos, h.trans (le_mul_of_one_le_left hn0.le hw.1)⟩, hp⟩, hi⟩
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ (n : ℝ)^2 / 2 ≤ p ∧ (p : ℝ) ≤ 2 * (n : ℝ)^2 := by
    obtain ⟨hmem, hprime⟩ := mem_filter.mp (mem_filter.mp hp).1
    have h := ((mem_localTerms hH hw.2.2).mp hmem).2
    rw [squareCenter, abs_le] at h
    exact ⟨hprime, by nlinarith [h.1, hw.2.2], by nlinarith [h.2, hw.2.2]⟩
  have hext := hbound S hS (fun p hp ↦ lt_of_not_ge (mem_filter.mp hp).2)
  simp_rw [mul_neg, sum_neg_distrib] at hext
  let b := 2 * log n / n
  have hsplit : b * localPrimeScore n (log n) =
      2 * centralPrimeMass n + ∑ p ∈ S, b * fullKernel (linearOffset n p) := by
    unfold localPrimeScore
    rw [mul_sum, ← sum_filter_add_sum_filter_not P (fun p ↦ |linearOffset n p| ≤ 1), hmem]
    congr 1
    rw [← mul_sum, centralPrimeMass]
    unfold b
    ring
  have hsmall : (102400002 : ℝ) / log n ^ 3 ≤ ε := by
    have hlog0 : 0 < log n := zero_lt_one.trans_le hw.1
    apply (div_le_iff₀ (pow_pos hlog0 3)).mpr
    calc
      _ ≤ log n * ε := (div_le_iff₀ he).mp hlog
      _ = ε * log n := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_self_pow₀ hw.1 (by decide : 3 ≠ 0)) he.le
  have hup : b * localPrimeScore n (log n) - (1 - 2 * cutoffAverage n) ≤
      (102400002 : ℝ) / (log n)^3 := by
    simpa only [one_pow, div_one] using hgap.2
  linarith only [hup, hsplit, hext, hsmall]

/-- The exact limiting exterior bound with the coefficient from Iwaniec's sieve. -/
theorem limsup_pointwise_average_iwaniec (rh : RiemannHypothesis) (hi : IwaniecShortIntervals) :
    limsup (fun n : ℕ ↦ cutoffAverage n + centralPrimeMass n) atTop ≤
      1 / 2 + (36 / 11) * fullKernelExteriorMass := by
  obtain ⟨c, hc, hm⟩ := pointwise_margin_with_mass rh
  have hlo : ∀ᶠ n : ℕ in atTop, 1 / 2 ≤ cutoffAverage n + centralPrimeMass n := by
    filter_upwards [hm, eventual_log_window (D := 1) le_rfl] with n h hw
    have hn : 0 ≤ log n := zero_le_one.trans hw.1
    exact (le_add_of_nonneg_right (by positivity)).trans h
  apply (limsup_le_iff' (isCoboundedUnder_le_of_eventually_le atTop hlo)
    (isBoundedUnder_of_eventually_le (pointwise_average_iwaniec rh hi zero_lt_one))).mpr
  intro y hy
  exact (pointwise_average_iwaniec rh hi (sub_pos.mpr hy)).mono (fun n h ↦ by linarith only [h])

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.limsup_pointwise_average_iwaniec' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.limsup_pointwise_average_iwaniec
