module

public import LegendreConjecture.SineDensity
import all LegendreConjecture.CubicTail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exterior domination for a finite weighted sum on the log-frequency scale. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Finset MeasureTheory Real

private theorem exterior_smoothing {ι : Type*} (S : Finset ι) (b u : ι → ℝ)
    {f : ℝ → ℝ} (hf : Integrable f)
    (hl : ∀ x y : ℝ, |f x - f y| ≤ 4 * |x - y|)
    (hb : ∀ i ∈ S, 0 ≤ b i) (hu : ∀ i ∈ S, 1 < |u i|) {w C : ℝ} (hw : 0 < w)
    (hbin : ∀ T ⊆ S, ∀ x : ℝ, (∀ i ∈ T, x ≤ u i ∧ u i ≤ x + w) →
      (∑ i ∈ T, b i) ≤ C) :
    (∑ i ∈ S, b i * f (u i)) ≤
      (C / w) * (∫ x : ℝ in {x : ℝ | 1 < |x|}, max (f x) 0) +
        4 * w * ∑ i ∈ S, b i := by
  classical
  let E : Set ℝ := {x : ℝ | 1 < |x|}
  let g : ℝ → ℝ := E.indicator (fun x ↦ max (f x) 0)
  have hE : MeasurableSet E := measurableSet_lt measurable_const continuous_abs.measurable
  have hg : Integrable g := hf.pos_part.indicator hE
  have hg0 (x : ℝ) : 0 ≤ g x := Set.indicator_nonneg (fun _ _ ↦ le_max_right _ _) x
  -- The averaging interval extends away from the central gap.
  let a (i : ι) : ℝ := if 0 ≤ u i then u i else u i - w
  let J (i : ι) : Set ℝ := Set.Icc (a i) (a i + w)
  let start (x : ℝ) : ℝ := if 0 ≤ x then x - w else x
  have hgeom (i : ι) (hi : i ∈ S) (x : ℝ) (hx : x ∈ J i) :
      x ∈ E ∧ |u i - x| ≤ w ∧ start x ≤ u i ∧ u i ≤ start x + w := by
    change a i ≤ x ∧ x ≤ a i + w at hx
    have he := hu i hi
    by_cases h : 0 ≤ u i
    · rw [abs_of_nonneg h] at he
      simp only [a, ite_eq_left h] at hx
      have hx0 := h.trans hx.1
      simp only [start, ite_eq_left hx0]
      exact ⟨by change 1 < |x|; rw [abs_of_nonneg hx0]; linarith only [he, hx.1],
        abs_le.mpr ⟨by linarith only [hx.2], by linarith only [hx.1, hw]⟩,
        by linarith only [hx.2], by linarith only [hx.1]⟩
    · have hi0 := lt_of_not_ge h
      rw [abs_of_neg hi0] at he
      simp only [a, ite_eq_right h, sub_add_cancel] at hx
      have hx0 := hx.2.trans_lt hi0
      simp only [start, ite_eq_right (not_le.mpr hx0)]
      exact ⟨by change 1 < |x|; rw [abs_of_neg hx0]; linarith only [he, hx.2],
        abs_le.mpr ⟨by linarith only [hx.2, hw], by linarith only [hx.1]⟩,
        hx.2, by linarith only [hx.1]⟩
  have hJ (i : ι) : MeasurableSet (J i) := measurableSet_Icc
  have hlen (i : ι) : volume.real (J i) = w := by
    simp [J, measureReal_def, volume_Icc, ENNReal.toReal_ofReal hw.le]
  have hpoint (i : ι) (hi : i ∈ S) :
      w * f (u i) ≤ (∫ x in J i, g x) + w * (4 * w) := by
    have hconst (c : ℝ) : IntegrableOn (fun _ : ℝ ↦ c) (J i) :=
      integrableOn_const measure_Icc_lt_top.ne
    have h := setIntegral_mono_on (hconst (f (u i))) (hg.integrableOn.add (hconst (4 * w)))
      (hJ i) (fun x hx ↦ show f (u i) ≤ g x + 4 * w from by
        obtain ⟨he, hd, _, _⟩ := hgeom i hi x hx
        change f (u i) ≤ E.indicator (fun y ↦ max (f y) 0) x + 4 * w
        rw [Set.indicator_of_mem he]
        have hl' := (le_abs_self (f (u i) - f x)).trans
          ((hl (u i) x).trans (mul_le_mul_of_nonneg_left hd (by norm_num)))
        linarith only [hl', le_max_left (f x) (0 : ℝ)])
    simpa only [integral_add' hg.integrableOn (hconst (4 * w)), setIntegral_const, hlen,
      smul_eq_mul] using h
  let A (i : ι) : ℝ → ℝ := (J i).indicator (fun x ↦ b i * g x)
  have hA (i : ι) : Integrable (A i) := (hg.const_mul (b i)).indicator (hJ i)
  have hAi (i : ι) : (∫ x : ℝ, A i x) = b i * ∫ x in J i, g x := by
    change (∫ x : ℝ, (J i).indicator (fun y ↦ b i * g y) x) = _
    rw [integral_indicator (hJ i), integral_const_mul]
  -- At each point, all intervals covering it come from one bin.
  have htotal : (∫ x : ℝ, ∑ i ∈ S, A i x) ≤ C * ∫ x : ℝ, g x := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ (fun i _ ↦ hA i)) (hg.const_mul C) ?_
    intro x
    let T := S.filter fun i ↦ x ∈ J i
    have hT : (∑ i ∈ T, b i) ≤ C :=
      hbin T (filter_subset _ _) (start x) (fun i hi ↦
        (hgeom i (mem_filter.mp hi).1 x (mem_filter.mp hi).2).2.2)
    calc
      (∑ i ∈ S, A i x) = ∑ i ∈ T, b i * g x := by
        rw [sum_filter]
        simp only [A, Set.indicator_apply]
      _ = (∑ i ∈ T, b i) * g x := (sum_mul ..).symm
      _ ≤ C * g x := mul_le_mul_of_nonneg_right hT (hg0 x)
  have hsum :
      w * (∑ i ∈ S, b i * f (u i)) ≤
        (∫ x : ℝ, ∑ i ∈ S, A i x) + w * (4 * w * ∑ i ∈ S, b i) := calc
    _ = ∑ i ∈ S, b i * (w * f (u i)) := by rw [mul_sum]; apply sum_congr rfl; intro i _; ring
    _ ≤ ∑ i ∈ S, b i * ((∫ x in J i, g x) + w * (4 * w)) :=
      sum_le_sum (fun i hi ↦ mul_le_mul_of_nonneg_left (hpoint i hi) (hb i hi))
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ ↦ hA i)]
      simp only [hAi, mul_add, sum_add_distrib]
      congr 1
      rw [← sum_mul]
      ring
  have hgint : (∫ x : ℝ, g x) = ∫ x : ℝ in E, max (f x) 0 := integral_indicator hE
  have h := hsum.trans (add_le_add htotal le_rfl)
  rw [hgint, mul_comm w (∑ i ∈ S, b i * f (u i))] at h
  calc
    _ ≤ (C * (∫ x : ℝ in E, max (f x) 0) + w * (4 * w * ∑ i ∈ S, b i)) / w :=
      (le_div_iff₀ hw).mpr h
    _ = _ := by field_simp; ring

private theorem quadratic_tail_of_unit_bins {ι : Type*} (S : Finset ι) (b u : ι → ℝ)
    {B D : ℝ} (hB : 0 ≤ B) (hD : 2 ≤ D) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hu : ∀ i ∈ S, D < |u i|)
    (hbin : ∀ x : ℝ, (∑ i ∈ S with x ≤ u i ∧ u i ≤ x + 1, b i) ≤ B)
    {f : ℝ → ℝ} (ht : ∀ x : ℝ, 2 ≤ |x| → |f x| ≤ 2 / |x| ^ 2) :
    (∑ i ∈ S, b i * f (u i)) ≤ 12 * B / D := by
  have hD0 : 0 < D := by linarith only [hD]
  have hscaled (x : ℝ) :
      (∑ i ∈ S with x ≤ u i / D ∧ u i / D ≤ x + 1, b i) ≤ (D + 1) * B := by
    simpa only [le_div_iff₀ hD0, div_le_iff₀ hD0, add_mul, one_mul] using
      band_mass_of_unit_bins S b u hB hD0.le hb hbin (x * D)
  have hfar (i : ι) (hi : i ∈ S) : 1 < |u i / D| := by
    rw [abs_div, abs_of_pos hD0, lt_div_iff₀ hD0, one_mul]
    exact hu i hi
  have hmass := exterior_mass_of_bins S b (fun i ↦ u i / D) hb (by positivity) hscaled hfar
  calc
    _ ≤ ∑ i ∈ S, (2 / D ^ 2) * (b i / (u i / D) ^ 2) := by
      apply sum_le_sum
      intro i hi
      calc
        _ ≤ b i * (2 / |u i| ^ 2) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (ht _ (hD.trans (hu i hi).le))) (hb i hi)
        _ = _ := by
          have hui : u i ≠ 0 := abs_pos.mp (hD0.trans (hu i hi))
          rw [sq_abs]
          field_simp [hD0.ne', hui]
    _ = (2 / D ^ 2) * ∑ i ∈ S, b i / (u i / D) ^ 2 := (mul_sum ..).symm
    _ ≤ (2 / D ^ 2) * (4 * ((D + 1) * B)) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = (8 * (D + 1) / D) * B / D := by field_simp; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hD0.le
      apply mul_le_mul_of_nonneg_right _ hB
      exact (div_le_iff₀ hD0).mpr (by linarith only [hD])

/-- An eventual density cap on bounded logarithmic bins controls the exterior
prime sum by the same multiple of the exterior positive-part integral. -/
theorem probe_exterior_le_of_bin_mass {η : ℝ → ℝ} (hη : SmoothBump η)
    {B : ℝ} (hB : 0 ≤ B)
    (hbin : ∀ {D w δ : ℝ}, 2 ≤ D → 0 < w → 0 < δ →
      ∀ᶠ n : ℕ in atTop, ∀ S ⊆ primeTerms n, ∀ x : ℝ,
        (∀ m ∈ S, |logOffset n m| ≤ D ∧ x ≤ logOffset n m ∧ logOffset n m ≤ x + w) →
        (∑ m ∈ S, primeWeight η n m) ≤ B * w + δ)
    {f : ℝ → ℝ} (hf : Integrable f)
    (hl : ∀ u v : ℝ, |f u - f v| ≤ 4 * |u - v|)
    (ht : ∀ u : ℝ, 2 ≤ |u| → |f u| ≤ 2 / |u| ^ 2)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∑ m ∈ primeTerms n with 1 < |logOffset n m|,
      primeWeight η n m * f (logOffset n m)) ≤
      B * (∫ x : ℝ in {x : ℝ | 1 < |x|}, max (f x) 0) + ε := by
  let I := ∫ x : ℝ in {x : ℝ | 1 < |x|}, max (f x) 0
  have hI : 0 ≤ I := integral_nonneg (fun _ ↦ le_max_right _ _)
  let D : ℝ := 2 + 72000 / ε
  have hD : 2 ≤ D := le_add_of_nonneg_right (by positivity)
  have hD0 : 0 < D := by linarith only [hD]
  have htail_budget : 12 * 2000 / D ≤ ε / 3 := by
    apply (div_le_iff₀ hD0).mpr
    have hmul := (div_le_iff₀ he).mp (show 72000 / ε ≤ D by dsimp [D]; linarith)
    linarith only [hmul, mul_comm D ε]
  let M := B * (2 * D) + 1
  have hM : 0 < M := by dsimp [M]; positivity
  let w := ε / (12 * M)
  have hw : 0 < w := by dsimp [w]; positivity
  have hw_budget : 4 * w * M = ε / 3 := by
    dsimp [w]
    field_simp [hM.ne']
    ring
  let δ := ε / (3 * (I + 1))
  have hI1 : 0 < I + 1 := by positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hd_budget : δ * I ≤ ε / 3 := calc
    _ ≤ δ * (I + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    _ = _ := by dsimp [δ]; field_simp [hI1.ne']
  filter_upwards [eventually_frequency_mass, eventually_ge_atTop (1 : ℕ),
    hbin hD hw (mul_pos hδ hw),
    hbin hD (show 0 < 2 * D by positivity) (show 0 < (1 : ℝ) by norm_num)]
    with n hmass hn hdensity hwindow
  let u := logOffset n
  let b := primeWeight η n
  let S := (primeTerms n).filter fun m ↦ 1 < |u m|
  let T := S.filter fun m ↦ |u m| ≤ D
  let U := S.filter fun m ↦ ¬ |u m| ≤ D
  have hS : S ⊆ primeTerms n := filter_subset _ _
  have hT : T ⊆ S := filter_subset _ _
  have hU : U ⊆ S := filter_subset _ _
  have hb (m : ℕ) : 0 ≤ b m := hη.toBumpBounds.weight_nonneg n m
  have hunit (V : Finset ℕ) (hV : V ⊆ S) (x : ℝ) :
      (∑ m ∈ V with x ≤ u m ∧ u m ≤ x + 1, b m) ≤ 2000 := by
    have hn' : (1 : ℝ) ^ 2 ≤ n := by
      simpa using (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    simpa only [div_one] using
      hmass η hη.le_one hη.support V (fun m hm ↦ (mem_Icc.mp (hS (hV hm))).1)
        1 le_rfl hn' x
  have hDc (m : ℕ) (hm : m ∈ T) : |u m| ≤ D := (mem_filter.mp hm).2
  have hcom_mass : (∑ m ∈ T, b m) ≤ M := by
    refine hwindow T (hT.trans hS) (-D) (fun m hm ↦ ?_)
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hDc m hm)
    exact ⟨hDc m hm, hlo, by linarith only [hhi]⟩
  have hcom :
      (∑ m ∈ T, b m * f (u m)) ≤ (B + δ) * I + 4 * w * M := by
    have hs := exterior_smoothing T b u hf hl (fun m _ ↦ hb m)
      (fun m hm ↦ (mem_filter.mp (hT hm)).2) hw
      (C := B * w + δ * w) (fun V hV x hx ↦
        hdensity V (hV.trans (hT.trans hS)) x (fun m hm ↦ ⟨hDc m (hV hm), hx m hm⟩))
    rw [← add_mul, mul_div_cancel_right₀ _ hw.ne'] at hs
    exact hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcom_mass (by positivity)))
  have htail : (∑ m ∈ U, b m * f (u m)) ≤ ε / 3 :=
    (quadratic_tail_of_unit_bins U b u (by norm_num) hD (fun m _ ↦ hb m)
      (fun m hm ↦ lt_of_not_ge (mem_filter.mp hm).2) (hunit U hU) ht).trans htail_budget
  change (∑ m ∈ S, b m * f (u m)) ≤ B * I + ε
  rw [← sum_filter_add_sum_filter_not S (fun m ↦ |u m| ≤ D)]
  calc
    _ ≤ ((B + δ) * I + 4 * w * M) + ε / 3 := add_le_add hcom htail
    _ = B * I + δ * I + 4 * w * M + ε / 3 := by ring
    _ ≤ _ := by linarith only [hd_budget, hw_budget]

/-- The exterior prime sum is eventually bounded by four times the exterior
integral of the positive part, up to any prescribed positive error. -/
theorem probe_exterior_le {η : ℝ → ℝ} (hη : SmoothBump η) {f : ℝ → ℝ} (hf : Integrable f)
    (hl : ∀ u v : ℝ, |f u - f v| ≤ 4 * |u - v|)
    (ht : ∀ u : ℝ, 2 ≤ |u| → |f u| ≤ 2 / |u| ^ 2)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (∑ m ∈ primeTerms n with 1 < |logOffset n m|,
      primeWeight η n m * f (logOffset n m)) ≤
      4 * (∫ x : ℝ in {x : ℝ | 1 < |x|}, max (f x) 0) + ε :=
  probe_exterior_le_of_bin_mass hη (by norm_num) (probe_bin_mass hη) hf hl ht he

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.probe_exterior_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.probe_exterior_le
