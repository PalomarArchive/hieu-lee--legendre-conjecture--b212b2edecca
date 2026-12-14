module

public import LegendreConjecture.UnconditionalPrimeGapRecord
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.NumberTheory.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A disjoint family of subintervals charges the length of every long prime gap to the
measure of exceptional short intervals, including gaps that cross the dyadic endpoint. -/

@[expose] public section

namespace LegendreConjecture.GapMassTransfer

open Finset Filter MeasureTheory Set GapPacking UnconditionalPrimeGapRecord

/-- Left endpoints in `[a,b]` whose following half-open window has no prime. -/
def primeFreeStarts (a b h : ℝ) : Set ℝ :=
  {y | y ∈ Icc a b ∧ ∀ p : ℕ, p.Prime → (p : ℝ) ∉ Ioc y (y + h)}

theorem measurableSet_primeFreeStarts (a b h : ℝ) :
    MeasurableSet (primeFreeStarts a b h) := by
  classical
  have heq : primeFreeStarts a b h =
      Icc a b ∩ ⋂ p : ℕ, if p.Prime then (Ico ((p : ℝ) - h) p)ᶜ else univ := by
    ext y
    simp only [primeFreeStarts, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    refine and_congr_right fun _ ↦ forall_congr' fun p ↦ ?_
    by_cases hp : p.Prime
    · simp only [hp, true_implies, ite_true, mem_compl_iff, Set.mem_Ioc, Set.mem_Ico]
      exact not_congr ⟨fun ⟨hl, hu⟩ ↦ ⟨by linarith, hl⟩,
        fun ⟨hl, hu⟩ ↦ ⟨hu, by linarith⟩⟩
    · simp [hp]
  rw [heq]
  apply measurableSet_Icc.inter (MeasurableSet.iInter fun p ↦ ?_)
  split
  · exact measurableSet_Ico.compl
  · exact MeasurableSet.univ

private theorem following_le_of_prime_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) : following p ≤ q := by
  apply (Nat.nth_add_one_le_iff Nat.infinite_setOfPred_prime hq).mpr
  rwa [Nat.nth_count hp]

private theorem lt_following {p : ℕ} (hp : p.Prime) : p < following p := by
  simpa [following, Nat.nth_count hp] using
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self (Nat.count Nat.Prime p))

private theorem following_le_twice {p : ℕ} (hp : p.Prime) : following p ≤ 2 * p := by
  obtain ⟨q, hq, hpq, hqu⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne_zero
  exact (following_le_of_prime_lt hp hq hpq).trans hqu

/-- A window of length at most half the gap threshold charges at least half of each
qualifying gap to prime-free starting points in `[x,4x]`. -/
theorem squareRootGapMass_le_two_measure {x h : ℝ}
    (hh : 0 ≤ h) (hhalf : h ≤ Real.sqrt x / 2) :
    squareRootGapMass x ≤ 2 * volume.real (primeFreeStarts x (4 * x) h) := by
  classical
  let s := squareRootGapStarts x
  let I (p : ℕ) := Ico (p : ℝ) ((following p : ℝ) - h)
  have hp_data {p : ℕ} (hp : p ∈ s) :
      x ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ∧ p.Prime ∧
        Real.sqrt x ≤ (following p : ℝ) - p := by
    obtain ⟨hmem, hl, hprime, hgap⟩ := mem_filter.mp hp
    have hfloor : p ≤ ⌊2 * x⌋₊ := Nat.lt_succ_iff.mp (mem_range.mp hmem)
    have hu : (p : ℝ) ≤ 2 * x :=
      (Nat.le_floor_iff' hprime.ne_zero).mp hfloor
    rw [Nat.cast_sub (lt_following hprime).le] at hgap
    exact ⟨hl, hu, hprime, hgap⟩
  have hdisjoint : Set.PairwiseDisjoint (↑s : Set ℕ) I := by
    intro p hp q hq hpq
    have horder {r t : ℕ} (hr : r ∈ s) (ht : t ∈ s) (hlt : r < t) :
        Disjoint (I r) (I t) := by
      have hu : (following r : ℝ) ≤ t := by
        exact_mod_cast following_le_of_prime_lt (hp_data hr).2.2.1 (hp_data ht).2.2.1 hlt
      exact disjoint_left.mpr fun y hyr hyt ↦
        (mem_Ico.mp hyr).2.not_ge (by linarith [(mem_Ico.mp hyt).1])
    exact (lt_or_gt_of_ne hpq).elim (horder hp hq) fun h ↦ (horder hq hp h).symm
  have hsubset : (⋃ p ∈ s, I p) ⊆ primeFreeStarts x (4 * x) h := by
    intro y hy
    simp only [mem_iUnion] at hy
    obtain ⟨p, hp, hy⟩ := hy
    obtain ⟨hlo, hup, hprime, _⟩ := hp_data hp
    have hright : (following p : ℝ) ≤ 2 * (p : ℝ) := by
      exact_mod_cast following_le_twice hprime
    obtain ⟨hpy, hyq⟩ := mem_Ico.mp hy
    refine ⟨⟨hlo.trans hpy, by linarith⟩, fun q hq hqmem ↦ ?_⟩
    have hpq : p < q := by
      exact_mod_cast (hpy.trans_lt (mem_Ioc.mp hqmem).1)
    have hqnext : (following p : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast following_le_of_prime_lt hprime hq hpq
    linarith [(mem_Ioc.mp hqmem).2]
  have hfinite : volume (primeFreeStarts x (4 * x) h) ≠ ⊤ :=
    measure_ne_top_of_subset (fun _ hy ↦ hy.1) (measure_Icc_lt_top.ne)
  calc
    squareRootGapMass x ≤ ∑ p ∈ s, 2 * volume.real (I p) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨_, _, hprime, hgap⟩ := hp_data hp
      rw [Nat.cast_sub (lt_following hprime).le, Real.volume_real_Ico_of_le]
      · linarith
      · linarith
    _ = 2 * volume.real (⋃ p ∈ s, I p) := by
      rw [measureReal_biUnion_finset hdisjoint (fun _ _ ↦ measurableSet_Ico)
        (fun _ _ ↦ measure_Ico_lt_top.ne), mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono hsubset hfinite) (by norm_num)

/-- Two adjacent dyadic blocks suffice at the fixed window lengths `√x/4` and `√(2x)/4`. -/
theorem squareRootGapMass_le_two_dyadic_measures (x : ℝ) :
    squareRootGapMass x ≤ 2 * (volume.real (primeFreeStarts x (2 * x) (Real.sqrt x / 4)) +
      volume.real (primeFreeStarts (2 * x) (4 * x) (Real.sqrt (2 * x) / 4))) := by
  let h := Real.sqrt x / 2
  have h₀ : Real.sqrt x / 4 ≤ h := by dsimp [h]; nlinarith [Real.sqrt_nonneg x]
  have h₁ : Real.sqrt (2 * x) / 4 ≤ h := by
    by_cases hx : 0 ≤ x
    · have hr : Real.sqrt (2 * x) ≤ 2 * Real.sqrt x := by
        apply (Real.sqrt_le_iff).2 ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt hx]
        linarith
      dsimp [h]
      linarith
    · simp [Real.sqrt_eq_zero_of_nonpos (show x ≤ 0 by linarith),
        Real.sqrt_eq_zero_of_nonpos (show 2 * x ≤ 0 by linarith), h]
  let A := primeFreeStarts x (2 * x) (Real.sqrt x / 4)
  let B := primeFreeStarts (2 * x) (4 * x) (Real.sqrt (2 * x) / 4)
  have hsubset : primeFreeStarts x (4 * x) h ⊆ A ∪ B := by
    rintro y ⟨⟨hlo, hup⟩, hy⟩
    by_cases hy' : y ≤ 2 * x
    · exact Or.inl ⟨⟨hlo, hy'⟩, fun p hp hp' ↦
        hy p hp (Ioc_subset_Ioc le_rfl (add_le_add_right h₀ y) hp')⟩
    · exact Or.inr ⟨⟨le_of_not_ge hy', hup⟩, fun p hp hp' ↦
        hy p hp (Ioc_subset_Ioc le_rfl (add_le_add_right h₁ y) hp')⟩
  have hfinite : volume (A ∪ B) ≠ ⊤ := by
    have hA : A ⊆ Icc x (2 * x) := fun _ hy ↦ hy.1
    have hB : B ⊆ Icc (2 * x) (4 * x) := fun _ hy ↦ hy.1
    exact measure_ne_top_of_subset (union_subset_union hA hB)
      ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2
        ⟨measure_Icc_lt_top, measure_Icc_lt_top⟩)).ne
  exact (squareRootGapMass_le_two_measure (h := h) (by dsimp [h]; positivity) le_rfl).trans
    (mul_le_mul_of_nonneg_left ((measureReal_mono hsubset hfinite).trans
      (measureReal_union_le A B)) (by norm_num))

/-- Dyadic bounds on the measure of prime-free starts at length `√x/4`. -/
def DyadicExceptionalMeasureBound (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    volume.real (primeFreeStarts x (2 * x) (Real.sqrt x / 4)) ≤ C * x ^ (α + ε)

theorem dyadicGapMassBound_of_exceptionalMeasure {α : ℝ}
    (hm : DyadicExceptionalMeasureBound α) : DyadicGapMassBound α := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := hm ε hε
  have htwo : Tendsto (fun x : ℝ ↦ 2 * x) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  refine ⟨2 * C * (1 + (2 : ℝ) ^ (α + ε)), by positivity, ?_⟩
  filter_upwards [hbound, htwo.eventually hbound, eventually_ge_atTop (0 : ℝ)]
    with x hx h₂ hx0
  change volume.real (primeFreeStarts (2 * x) (2 * (2 * x)) (Real.sqrt (2 * x) / 4)) ≤
    C * (2 * x) ^ (α + ε) at h₂
  rw [show 2 * (2 * x) = 4 * x by ring] at h₂
  calc
    squareRootGapMass x ≤ _ := squareRootGapMass_le_two_dyadic_measures x
    _ ≤ 2 * (C * x ^ (α + ε) + C * (2 * x) ^ (α + ε)) := by linarith
    _ = _ := by rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx0]; ring

private theorem theta_eq_of_primeFree {y h : ℝ} (hy : 0 ≤ y) (hh : 0 ≤ h)
    (hf : ∀ p : ℕ, p.Prime → (p : ℝ) ∉ Ioc y (y + h)) :
    Chebyshev.theta (y + h) = Chebyshev.theta y := by
  rw [Chebyshev.theta_eq_sum_primesLE, Chebyshev.theta_eq_sum_primesLE]
  congr 1
  ext p
  simp only [Nat.mem_primesLE, Nat.le_floor_iff hy, Nat.le_floor_iff (add_nonneg hy hh)]
  refine ⟨fun ⟨hle, hp⟩ ↦ ⟨?_, hp⟩, fun ⟨hle, hp⟩ ↦ ⟨by linarith, hp⟩⟩
  exact le_of_not_gt fun hlt ↦ hf p hp ⟨hlt, hle⟩

/-- The real short-interval variance for the prime-only Chebyshev function. -/
noncomputable def thetaVariance (x h : ℝ) : ℝ :=
  ∫ y in Icc x (2 * x), (Chebyshev.theta (y + h) - Chebyshev.theta y - h) ^ 2

private theorem variance_integrableOn {F : ℝ → ℝ} (hF : Monotone F)
    (hF0 : ∀ y, 0 ≤ F y) {x h : ℝ} (hh : 0 ≤ h) :
    IntegrableOn (fun y ↦ (F (y + h) - F y - h) ^ 2) (Icc x (2 * x)) := by
  have hg : Measurable (fun y ↦ (F (y + h) - F y - h) ^ 2) :=
    (((hF.measurable.comp (measurable_id.add_const h)).sub hF.measurable).sub_const h).pow_const _
  refine IntegrableOn.of_bound measure_Icc_lt_top hg.aestronglyMeasurable
    ((F (2 * x + h) + h) ^ 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
  have hlo := hF (show y ≤ y + h by linarith)
  have hup := hF (add_le_add_left (mem_Icc.mp hy).2 h)
  have habs : |F (y + h) - F y - h| ≤ F (2 * x + h) + h := by
    exact abs_le.mpr ⟨by linarith [hF0 (2 * x + h)], by linarith [hF0 y]⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le_sq.mpr (habs.trans (le_abs_self _))

theorem primeFree_measure_le_thetaVariance {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    volume.real (primeFreeStarts x (2 * x) h) ≤ thetaVariance x h / h ^ 2 := by
  let E := primeFreeStarts x (2 * x) h
  let g := fun y ↦ (Chebyshev.theta (y + h) - Chebyshev.theta y - h) ^ 2
  have hE : E ⊆ Icc x (2 * x) := fun _ hy ↦ hy.1
  have hi := variance_integrableOn Chebyshev.theta_mono Chebyshev.theta_nonneg hh.le (x := x)
  rw [le_div_iff₀ (sq_pos_of_pos hh)]
  calc
    volume.real E * h ^ 2 = ∫ _ in E, h ^ 2 := by rw [setIntegral_const, smul_eq_mul]
    _ = ∫ y in E, g y := by
      apply setIntegral_congr_fun (measurableSet_primeFreeStarts _ _ _)
      intro y hy
      rw [show g y = h ^ 2 by
        dsimp [g]
        rw [theta_eq_of_primeFree (hx.trans hy.1.1) hh.le hy.2]
        ring]
    _ ≤ thetaVariance x h :=
      setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall hE)

/-- A normalized Selberg-type variance bound at the tested window length implies the
same gap-mass exponent. The variance is for weights `log p` on primes alone. -/
theorem dyadicGapMassBound_of_thetaVariance {α : ℝ}
    (hv : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      thetaVariance x (Real.sqrt x / 4) ≤ C * x ^ (α + ε) * (Real.sqrt x / 4) ^ 2) :
    DyadicGapMassBound α := by
  apply dyadicGapMassBound_of_exceptionalMeasure
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := hv ε hε
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbound, eventually_gt_atTop (0 : ℝ)] with x h hx
  have hh : 0 < Real.sqrt x / 4 := by positivity
  exact (primeFree_measure_le_thetaVariance hx.le hh).trans ((div_le_iff₀ (by positivity)).mpr h)

/-- The conventional short-interval Selberg variance includes proper prime powers. -/
noncomputable def psiVariance (x h : ℝ) : ℝ :=
  ∫ y in Icc x (2 * x), (Chebyshev.psi (y + h) - Chebyshev.psi y - h) ^ 2

private noncomputable def powerMass (y : ℝ) : ℝ := Chebyshev.psi y - Chebyshev.theta y

private theorem powerMass_mono : Monotone powerMass := by
  classical
  intro a b hab
  simp only [powerMass, Chebyshev.psi_sub_theta_eq_sum_not_prime]
  exact sum_le_sum_of_subset_of_nonneg
    (filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (Nat.floor_mono hab)))
    (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)

private theorem powerMass_nonneg (y : ℝ) : 0 ≤ powerMass y :=
  sub_nonneg.mpr (Chebyshev.theta_le_psi y)

/-- Only the boundary terms survive when integrating a translated increment. -/
private theorem interval_integral_increment_le {F : ℝ → ℝ}
    (hF : Monotone F) (hF0 : ∀ y, 0 ≤ F y) {a b h : ℝ} (hab : a ≤ b) (hh : 0 ≤ h) :
    (∫ y in Icc a b, F (y + h) - F y) ≤ h * F (b + h) := by
  have hm : Monotone (fun y ↦ F (y + h)) :=
    fun _ _ hle ↦ hF (add_le_add_left hle h)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_sub hm.intervalIntegrable hF.intervalIntegrable,
    intervalIntegral.integral_comp_add_right]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := a) (b := a + h) (c := b + h) hF.intervalIntegrable hF.intervalIntegrable
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (a := a) (b := b) (c := b + h) hF.intervalIntegrable hF.intervalIntegrable
  have hnonneg := intervalIntegral.integral_nonneg_of_forall (μ := volume)
    (show a ≤ a + h by linarith) hF0
  have hup : (∫ y in b..b + h, F y) ≤ (∫ _y in b..b + h, F (b + h)) :=
    intervalIntegral.integral_mono_on (μ := volume) (by linarith) hF.intervalIntegrable
      intervalIntegrable_const (fun _ hy ↦ hF hy.2)
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at hup
  linarith

/-- On a prime-free window the normalized variance charge can lose only a first
moment of the proper prime-power increment. Averaging that increment costs at
most the total proper prime-power mass at the upper endpoint. -/
theorem primeFree_measure_le_psiVariance {x h : ℝ} (hx : 0 ≤ x) (hh : 0 < h) :
    volume.real (primeFreeStarts x (2 * x) h) ≤ psiVariance x h / h ^ 2 +
      2 * (Chebyshev.psi (2 * x + h) - Chebyshev.theta (2 * x + h)) := by
  let E := primeFreeStarts x (2 * x) h
  let D := Icc x (2 * x)
  let g := fun y ↦ (Chebyshev.psi (y + h) - Chebyshev.psi y - h) ^ 2
  let w := fun y ↦ powerMass (y + h) - powerMass y
  have hE : E ⊆ D := fun _ hy ↦ hy.1
  have hg : IntegrableOn g D :=
    variance_integrableOn Chebyshev.psi_mono Chebyshev.psi_nonneg hh.le
  have hw0 (y : ℝ) : 0 ≤ w y :=
    sub_nonneg.mpr (powerMass_mono (show y ≤ y + h by linarith))
  have hw : IntegrableOn w D := by
    have hm : Monotone (fun y ↦ powerMass (y + h)) :=
      fun _ _ hle ↦ powerMass_mono (add_le_add_left hle h)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : x ≤ 2 * x)).1
      (hm.intervalIntegrable.sub powerMass_mono.intervalIntegrable)
  have hu : IntegrableOn (fun y ↦ g y + (2 * h) * w y) D := hg.add (hw.const_mul _)
  have hEfinite : volume E ≠ ⊤ := measure_ne_top_of_subset hE measure_Icc_lt_top.ne
  have hcharge : ∀ y ∈ E, h ^ 2 ≤ g y + (2 * h) * w y := by
    intro y hy
    dsimp [g, w, powerMass]
    rw [theta_eq_of_primeFree (hx.trans hy.1.1) hh.le hy.2]
    nlinarith [sq_nonneg (Chebyshev.psi (y + h) - Chebyshev.psi y)]
  have hpow : (∫ y in D, w y) ≤ h * powerMass (2 * x + h) :=
    interval_integral_increment_le powerMass_mono powerMass_nonneg (by linarith) hh.le
  change volume.real E ≤ psiVariance x h / h ^ 2 + 2 * powerMass (2 * x + h)
  rw [← sub_le_iff_le_add, le_div_iff₀ (sq_pos_of_pos hh)]
  have htotal : volume.real E * h ^ 2 ≤
      psiVariance x h + 2 * powerMass (2 * x + h) * h ^ 2 := by
    calc
      volume.real E * h ^ 2 ≤ ∫ y in E, g y + (2 * h) * w y := by
        rw [mul_comm (volume.real E)]
        have hmeas : MeasurableSet E := measurableSet_primeFreeStarts _ _ _
        exact setIntegral_ge_of_const_le_real hmeas hEfinite hcharge (hu.mono_set hE)
      _ ≤ ∫ y in D, g y + (2 * h) * w y :=
        setIntegral_mono_set hu (Filter.Eventually.of_forall fun y ↦
          add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (hw0 y)))
          (Filter.Eventually.of_forall hE)
      _ = psiVariance x h + (2 * h) * (∫ y in D, w y) := by
        change _ = (∫ y in D, g y) + (2 * h) * (∫ y in D, w y)
        rw [integral_add hg (hw.const_mul _), integral_const_mul]
      _ ≤ psiVariance x h + 2 * powerMass (2 * x + h) * h ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2 * h by positivity)]
  rw [sub_mul]
  linarith

/-- At exponent at least one half, the global prime-power budget is absorbed by
the Selberg variance bound. The normalized variance remains the analytic premise. -/
theorem dyadicGapMassBound_of_psiVariance {α : ℝ} (hα : 1 / 2 ≤ α)
    (hv : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      psiVariance x (Real.sqrt x / 4) ≤ C * x ^ (α + ε) * (Real.sqrt x / 4) ^ 2) :
    DyadicGapMassBound α := by
  apply dyadicGapMassBound_of_exceptionalMeasure
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := hv ε hε
  obtain ⟨A, hA⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let B := |A| + 1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨C + 4 * B, by positivity, ?_⟩
  filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with x h hx
  let r := Real.sqrt x
  have hx0 : 0 ≤ x := by linarith
  have hh : 0 < r / 4 := by dsimp [r]; positivity
  have hrx : r ≤ x := Real.sqrt_le_self_iff.mpr (Or.inr hx)
  have hr : r ≤ x ^ (α + ε) := by
    rw [show r = x ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow x]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hroot : Real.sqrt (2 * x + r / 4) ≤ 2 * r := by
    apply (Real.sqrt_le_iff).2 ⟨by dsimp [r]; positivity, ?_⟩
    rw [mul_pow, show r ^ 2 = x from Real.sq_sqrt hx0]
    linarith
  have hp : powerMass (2 * x + r / 4) ≤ 2 * B * x ^ (α + ε) := by
    calc
      _ ≤ A * Real.sqrt (2 * x + r / 4) := hA _
      _ ≤ B * Real.sqrt (2 * x + r / 4) := mul_le_mul_of_nonneg_right
        (by dsimp [B]; linarith [le_abs_self A]) (Real.sqrt_nonneg _)
      _ ≤ B * (2 * r) := mul_le_mul_of_nonneg_left hroot hB.le
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hr hB.le]
  have hv' : psiVariance x (r / 4) / (r / 4) ^ 2 ≤ C * x ^ (α + ε) :=
    (div_le_iff₀ (sq_pos_of_pos hh)).mpr h
  have he := primeFree_measure_le_psiVariance hx0 hh
  change _ ≤ _ + 2 * powerMass (2 * x + r / 4) at he
  exact he.trans (by linarith)

/-- If every unmarked comparison anchor gives a prime, each empty window fits into
a cell just before a marked anchor. Here `d` is the spacing and `δ` the relative length. -/
theorem primeFree_measure_le_card_grid {x h d δ : ℝ} (hx : 0 ≤ x)
    (hd : 0 < d) (hdx : d ≤ x) (hδ : 0 ≤ δ) (hfit : d + 3 * x * δ ≤ h)
    (bad : Finset ℕ)
    (hgood : ∀ m : ℕ, x ≤ (m : ℝ) * d → (m : ℝ) * d ≤ 3 * x → m ∉ bad →
      ∃ p : ℕ, p.Prime ∧ (p : ℝ) ∈ Ioc ((m : ℝ) * d) (((m : ℝ) * d) * (1 + δ))) :
    volume.real (primeFreeStarts x (2 * x) h) ≤ (bad.card : ℝ) * d := by
  let I (m : ℕ) := Ico ((m : ℝ) * d - d) ((m : ℝ) * d)
  have hsubset : primeFreeStarts x (2 * x) h ⊆ ⋃ m ∈ bad, I m := by
    rintro y ⟨⟨hlo, hup⟩, hy⟩
    let m := ⌊y / d⌋₊ + 1
    have hyl : y < (m : ℝ) * d := (div_lt_iff₀ hd).mp (by
      simpa [m] using Nat.lt_floor_add_one (y / d))
    have hyu : (m : ℝ) * d ≤ y + d := by
      have hf := Nat.floor_le (div_nonneg (hx.trans hlo) hd.le : 0 ≤ y / d)
      have hmul := (le_div_iff₀ hd).mp hf
      simpa only [m, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_le_add_iff_right] using hmul
    have hm : (m : ℝ) * d ≤ 3 * x := by linarith
    have hbad : m ∈ bad := by
      by_contra h
      obtain ⟨p, hp, hpwindow⟩ := hgood m (hlo.trans hyl.le) hm h
      have hupper := mul_le_mul_of_nonneg_right hm hδ
      exact hy p hp ⟨hyl.trans hpwindow.1, by linarith [hpwindow.2]⟩
    exact mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨hbad, ⟨by linarith, hyl⟩⟩⟩
  have hfinite : volume (⋃ m ∈ bad, I m) ≠ ⊤ := by
    apply ne_of_lt
    exact (measure_biUnion_finset_le bad I).trans_lt
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_Ico_lt_top)
  calc
    _ ≤ volume.real (⋃ m ∈ bad, I m) := measureReal_mono hsubset hfinite
    _ ≤ ∑ m ∈ bad, volume.real (I m) := measureReal_biUnion_finset_le bad I
    _ = _ := by
      simp [I, Real.volume_real_Ico_of_le (sub_le_self _ hd.le)]

/-- The comparison anchor spacing in the square-root case of Järviniemi §1.2. -/
noncomputable def comparisonSpacing (x : ℝ) : ℝ :=
  Real.sqrt x / (Real.log (Real.log x)) ^ 4

/-- The relative comparison window length in the square-root case. -/
noncomputable def comparisonRelativeLength (x : ℝ) : ℝ :=
  1 / (Real.sqrt x * (Real.log (Real.log x)) ^ 2)

/-- The positive lower-sieve comparison is only needed at grid anchors. The
exception budget is a bound on the number of marked anchors, before multiplying
by their spacing to obtain a bound in real starting-point measure. -/
def SparseComparisonExceptions (ρ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    ∃ bad : Finset ℕ, (bad.card : ℝ) ≤ C * x ^ (ρ + ε) ∧
      ∀ m : ℕ, x ≤ (m : ℝ) * comparisonSpacing x →
        (m : ℝ) * comparisonSpacing x ≤ 3 * x → m ∉ bad →
        ∃ p : ℕ, p.Prime ∧
          (p : ℝ) ∈ Ioc ((m : ℝ) * comparisonSpacing x)
            (((m : ℝ) * comparisonSpacing x) * (1 + comparisonRelativeLength x))

theorem dyadicExceptionalMeasureBound_of_sparseComparison {ρ : ℝ}
    (hs : SparseComparisonExceptions ρ) : DyadicExceptionalMeasureBound (1 / 2 + ρ) := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := hs ε hε
  refine ⟨C, hC, ?_⟩
  have hlog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hbound, hlog.eventually_ge_atTop 4, eventually_ge_atTop (1 : ℝ)]
    with x hex hL hx
  obtain ⟨bad, hbad, hgood⟩ := hex
  let L := Real.log (Real.log x)
  let r := Real.sqrt x
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hsq : r ^ 2 = x := Real.sq_sqrt (by linarith)
  have hrx : r ≤ x := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by linarith, by nlinarith⟩
  change 4 ≤ L at hL
  have hL₂ : 16 ≤ L ^ 2 := by nlinarith
  have hL₄ : 256 ≤ L ^ 4 := by nlinarith [sq_nonneg (L ^ 2 - 16)]
  have hd : comparisonSpacing x ≤ r / 256 :=
    div_le_div_of_nonneg_left hr.le (by norm_num) hL₄
  have hδ : x * comparisonRelativeLength x ≤ r / 16 := by
    change x * (1 / (r * L ^ 2)) ≤ r / 16
    rw [mul_one_div, ← hsq, sq, mul_div_mul_left _ _ hr.ne']
    exact div_le_div_of_nonneg_left hr.le (by norm_num) hL₂
  have hdpos : 0 < comparisonSpacing x := by
    change 0 < r / L ^ 4
    positivity
  have hδnonneg : 0 ≤ comparisonRelativeLength x := by unfold comparisonRelativeLength; positivity
  calc
    volume.real (primeFreeStarts x (2 * x) (r / 4)) ≤ (bad.card : ℝ) * comparisonSpacing x :=
      primeFree_measure_le_card_grid (by linarith) hdpos (by linarith) hδnonneg
        (by linarith) bad hgood
    _ ≤ (C * x ^ (ρ + ε)) * r :=
      mul_le_mul hbad (by linarith) hdpos.le (by positivity)
    _ = C * x ^ (1 / 2 + ρ + ε) := by
      rw [show r = x ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow x, mul_assoc,
        ← Real.rpow_add (by linarith : 0 < x)]
      congr 2
      ring

theorem dyadicGapMassBound_of_sparseComparison {ρ : ℝ}
    (hs : SparseComparisonExceptions ρ) : DyadicGapMassBound (1 / 2 + ρ) :=
  dyadicGapMassBound_of_exceptionalMeasure (dyadicExceptionalMeasureBound_of_sparseComparison hs)

/-- The terminal lower-sieve output: outside finitely many exceptional comparison
anchors, the short window contains an integer with no prime factor below `2√x`.
A positive lower bound for the short Buchstab sum implies this condition. -/
def SparseRoughComparisonExceptions (ρ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    ∃ bad : Finset ℕ, (bad.card : ℝ) ≤ C * x ^ (ρ + ε) ∧
      ∀ m : ℕ, x ≤ (m : ℝ) * comparisonSpacing x →
        (m : ℝ) * comparisonSpacing x ≤ 3 * x → m ∉ bad →
        ∃ n : ℕ, 2 * Real.sqrt x ≤ (n.minFac : ℝ) ∧
          (n : ℝ) ∈ Ioc ((m : ℝ) * comparisonSpacing x)
            (((m : ℝ) * comparisonSpacing x) * (1 + comparisonRelativeLength x))

/-- In the comparison range the rough survivors are prime, since the right
endpoint of the window is strictly below `4x`. -/
theorem sparseComparison_of_rough {ρ : ℝ} (hs : SparseRoughComparisonExceptions ρ) :
    SparseComparisonExceptions ρ := by
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := hs ε hε
  refine ⟨C, hC, ?_⟩
  have hlog := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [hbound, hlog.eventually_ge_atTop 4, eventually_ge_atTop (1 : ℝ)]
    with x hex hL hx
  obtain ⟨bad, hbad, hgood⟩ := hex
  refine ⟨bad, hbad, fun m hm hmu hmb ↦ ?_⟩
  obtain ⟨n, hrough, hwindow⟩ := hgood m hm hmu hmb
  refine ⟨n, ?_, hwindow⟩
  by_contra hn
  have hnpos : 0 < n := by
    have hpos : (0 : ℝ) < (n : ℝ) := by linarith [hwindow.1]
    exact_mod_cast hpos
  have hfac : (n.minFac : ℝ) ^ 2 ≤ n := by exact_mod_cast Nat.minFac_sq_le_self hnpos hn
  have hr := Real.sq_sqrt (show 0 ≤ x by linarith)
  have hsq : 4 * x ≤ (n.minFac : ℝ) ^ 2 := by
    rw [← hr, ← show (2 : ℝ) ^ 2 = 4 by norm_num, ← mul_pow]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mpr hrough
  have hδ : comparisonRelativeLength x ≤ 1 / 4 := by
    have hroot : 1 ≤ Real.sqrt x := by
      simpa using Real.sqrt_le_sqrt hx
    change 4 ≤ Real.log (Real.log x) at hL
    have hlog₂ : 16 ≤ (Real.log (Real.log x)) ^ 2 := by nlinarith
    unfold comparisonRelativeLength
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul hroot hlog₂ (by norm_num : (0 : ℝ) ≤ 16) (by positivity)]
  have hu : (n : ℝ) ≤ ((m : ℝ) * comparisonSpacing x) * (1 + (1 / 4 : ℝ)) :=
    hwindow.2.trans (mul_le_mul_of_nonneg_left (add_le_add_right hδ 1)
      (le_trans (by linarith) hm))
  linarith

/-- The paper's finer benchmark, from its lower-sieve output with exception exponent
`49/1000`. This uses the same mass and run definitions as the existing transfer. -/
theorem record_runs_of_roughComparison (hs : SparseRoughComparisonExceptions (49 / 1000))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε < 451 / 500) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
      ((emptyIndices N).card : ℝ) ≤ C * (N : ℝ) ^ (49 / 500 + ε) ∧
      ∃ a L : ℕ, N ≤ a ∧ a + L ≤ 2 * N ∧
        c * (N : ℝ) ^ (451 / 500 - ε) ≤ L ∧
        ∀ n ∈ Finset.Ico a (a + L), (primesBetweenSquares n).Nonempty := by
  have hm : DyadicGapMassBound (549 / 1000) := by
    simpa only [show (1 / 2 + 49 / 1000 : ℝ) = 549 / 1000 by norm_num] using
      dyadicGapMassBound_of_sparseComparison (sparseComparison_of_rough hs)
  simpa only [show (2 * (549 / 1000 : ℝ) - 1) = 49 / 500 by norm_num,
    show (2 - 2 * (549 / 1000 : ℝ)) = 451 / 500 by norm_num] using
    world_record_exponent_chain (by norm_num) hε
      (by linarith : ε < 2 - 2 * (549 / 1000 : ℝ)) hm

end LegendreConjecture.GapMassTransfer

end

/-- info: 'LegendreConjecture.GapMassTransfer.dyadicGapMassBound_of_psiVariance' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.GapMassTransfer.dyadicGapMassBound_of_psiVariance

/-- info: 'LegendreConjecture.GapMassTransfer.record_runs_of_roughComparison' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.GapMassTransfer.record_runs_of_roughComparison
