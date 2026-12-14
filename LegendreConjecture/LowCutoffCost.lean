module

public import LegendreConjecture.SineDensity
import LegendreConjecture.FrequencyMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The aggregate correction for dropping the initial half-unit of the cutoff window. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Finset Real
open scoped Topology

private noncomputable def lowEnvelopeProfile (r : ℝ) : ℝ :=
  (1 + cos (r / 2)) / r ^ 2

private theorem lowEnvelopeProfile_nonneg (r : ℝ) : 0 ≤ lowEnvelopeProfile r :=
  div_nonneg (by linarith only [neg_one_le_cos (r / 2)]) (sq_nonneg r)

private theorem lowEnvelopeProfile_continuous : ContinuousOn lowEnvelopeProfile (Set.Ioi 0) := by
  unfold lowEnvelopeProfile
  exact (by fun_prop : Continuous (fun r : ℝ ↦ 1 + cos (r / 2))).continuousOn.div
    (by fun_prop) (fun r hr ↦ pow_ne_zero 2 (ne_of_gt hr))

private theorem integral_lowEnvelopeProfile_le {R : ℝ} (hR : 2 * π ≤ R) :
    (∫ r in (2 * π)..R, lowEnvelopeProfile r) ≤ 1 / (2 * π) := by
  let F (r : ℝ) := -1 / r + 2 * sin (r / 2) / r ^ 2 - 8 * (1 + cos (r / 2)) / r ^ 3
  let D (r : ℝ) := lowEnvelopeProfile r + 24 * (1 + cos (r / 2)) / r ^ 4
  have hpos {r : ℝ} (hr : r ∈ Set.uIcc (2 * π) R) : 0 < r := by
    rw [Set.uIcc_of_le hR] at hr
    exact (show 0 < 2 * π by positivity).trans_le hr.1
  have hderiv (r : ℝ) (hr : r ∈ Set.uIcc (2 * π) R) : HasDerivAt F (D r) r := by
    have hr0 := (hpos hr).ne'
    have hid := hasDerivAt_id r
    have hr2 := hid.div_const 2
    have hs := ((hasDerivAt_sin (r / 2)).comp r hr2).const_mul 2
    have hc := ((hasDerivAt_cos (r / 2)).comp r hr2).const_add 1 |>.const_mul 8
    convert (((hasDerivAt_const r (-1 : ℝ)).div hid hr0).add
      (hs.div (hid.pow 2) (pow_ne_zero 2 hr0))).sub
      (hc.div (hid.pow 3) (pow_ne_zero 3 hr0)) using 1
    · rfl
    · simp only [D, lowEnvelopeProfile, id_eq, Function.comp_apply, Pi.pow_apply,
        Nat.reduceSub, Nat.cast_ofNat]
      field_simp [hr0]
      ring
  have hinterval : Set.uIcc (2 * π) R ⊆ Set.Ioi (0 : ℝ) := fun _ hr ↦ hpos hr
  have hp : IntervalIntegrable lowEnvelopeProfile MeasureTheory.volume (2 * π) R :=
    (lowEnvelopeProfile_continuous.mono hinterval).intervalIntegrable
  have hD : IntervalIntegrable D MeasureTheory.volume (2 * π) R := by
    unfold D
    apply hp.add
    exact ContinuousOn.intervalIntegrable
      ((by fun_prop : Continuous (fun r : ℝ ↦ 24 * (1 + cos (r / 2)))).continuousOn.div
        (by fun_prop) (fun r hr ↦ pow_ne_zero 4 (hpos hr).ne'))
  have hF0 : F (2 * π) = - (1 / (2 * π)) := by
    dsimp [F]
    rw [show (2 * π) / 2 = π by ring, sin_pi, cos_pi]
    ring
  have hFR : F R ≤ 0 := by
    have hR2 : 2 ≤ R := by linarith only [hR, pi_gt_three]
    have hpR : 0 < R := by linarith only [hR2]
    have hs : 2 * sin (R / 2) ≤ R := by linarith only [sin_le_one (R / 2), hR2]
    have hterm := (div_le_div_of_nonneg_right hs (sq_nonneg R))
    rw [show R / R ^ 2 = 1 / R by field_simp [hpR.ne']] at hterm
    have hextra : 0 ≤ 8 * (1 + cos (R / 2)) / R ^ 3 :=
      div_nonneg (by linarith only [neg_one_le_cos (R / 2)]) (by positivity)
    dsimp [F]
    rw [neg_div]
    linarith only [hterm, hextra]
  calc
    _ ≤ ∫ r in (2 * π)..R, D r := by
      apply intervalIntegral.integral_mono_on hR hp hD
      intro r hr
      exact le_add_of_nonneg_right (div_nonneg
        (by linarith only [neg_one_le_cos (r / 2)]) (by positivity))
    _ = F R - F (2 * π) := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hD
    _ ≤ _ := by rw [hF0]; linarith only [hFR]

private theorem sum_mul_eq_sum_fibers {ι κ : Type*} [DecidableEq κ]
    (S : Finset ι) (T : Finset κ) (f : ι → κ) (b : ι → ℝ) (g : κ → ℝ)
    (hf : ∀ i ∈ S, f i ∈ T) :
    (∑ i ∈ S, b i * g (f i)) = ∑ j ∈ T, (∑ i ∈ S with f i = j, b i) * g j := by
  rw [← sum_fiberwise_of_maps_to hf]
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]

private theorem absolute_bin_mass {ι : Type*} (S : Finset ι) (u b : ι → ℝ) {w M : ℝ}
    (hbin : ∀ T ⊆ S, ∀ x : ℝ, (∀ i ∈ T, x ≤ u i ∧ u i ≤ x + w) →
      (∑ i ∈ T, b i) ≤ M) (T : Finset ι) (hT : T ⊆ S) (x : ℝ)
    (hx : ∀ i ∈ T, x ≤ |u i| ∧ |u i| ≤ x + w) :
    (∑ i ∈ T, b i) ≤ 2 * M := by
  classical
  have hpos : (∑ i ∈ T with 0 ≤ u i, b i) ≤ M := by
    apply hbin _ ((filter_subset _ _).trans hT) x
    intro i hi
    obtain ⟨hiT, hi0⟩ := mem_filter.mp hi
    simpa only [abs_of_nonneg hi0] using hx i hiT
  have hneg : (∑ i ∈ T with ¬ 0 ≤ u i, b i) ≤ M := by
    apply hbin _ ((filter_subset _ _).trans hT) (- (x + w))
    intro i hi
    obtain ⟨hiT, hi0⟩ := mem_filter.mp hi
    obtain ⟨hl, hu⟩ := hx i hiT
    rw [abs_of_neg (lt_of_not_ge hi0)] at hl hu
    constructor <;> linarith
  rw [← sum_filter_add_sum_filter_not T (fun i ↦ 0 ≤ u i) b]
  linarith only [hpos, hneg]

private theorem tail_envelope_sum {ι : Type*} (S : Finset ι) (u b : ι → ℝ) {N : ℕ}
    (hN : 2 ≤ N) (hb : ∀ i ∈ S, 0 ≤ b i) {M : ℝ} (hM : 0 ≤ M)
    (hbin : ∀ T ⊆ S, ∀ x : ℝ, (∀ i ∈ T, x ≤ u i ∧ u i ≤ x + 1) → (∑ i ∈ T, b i) ≤ M)
    (hS : ∀ i ∈ S, (N : ℝ) ≤ |u i|) :
    (∑ i ∈ S, b i * lowEnvelopeProfile |u i|) ≤ 4 * M / ((N : ℝ) - 1) := by
  let j (i : ι) := ⌊|u i| - (N : ℝ)⌋₊
  let q (k : ℕ) := 1 / ((N : ℝ) + k - 1)
  let L := S.sup j + 1
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hfloor (i : ι) (hi : i ∈ S) :
      (N : ℝ) + j i ≤ |u i| ∧ |u i| ≤ (N : ℝ) + j i + 1 := by
    have hl : (j i : ℝ) ≤ |u i| - (N : ℝ) := Nat.floor_le (sub_nonneg.mpr (hS i hi))
    have hr : |u i| - (N : ℝ) < (j i : ℝ) + 1 := Nat.lt_floor_add_one _
    constructor <;> linarith only [hl, hr]
  have hqpos (k : ℕ) : 0 < (N : ℝ) + k - 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hq (k : ℕ) : 2 * (q k - q (k + 1)) = 2 / (((N : ℝ) + k - 1) * (N + k)) := by
    have hkn : 0 < (N : ℝ) + k := by linarith only [hqpos k]
    simp only [q, Nat.cast_add, Nat.cast_one]
    rw [show (N : ℝ) + (k + 1) - 1 = N + k by ring]
    field_simp [(hqpos k).ne', hkn.ne']
    ring
  have hbound (i : ι) (hi : i ∈ S) :
      lowEnvelopeProfile |u i| ≤ 2 * (q (j i) - q (j i + 1)) := by
    rw [hq]
    have hden : 0 < (N : ℝ) + j i := by linarith only [hqpos (j i)]
    calc
      lowEnvelopeProfile |u i| ≤ 2 / |u i| ^ 2 :=
        div_le_div_of_nonneg_right (by linarith only [cos_le_one (|u i| / 2)]) (sq_nonneg _)
      _ ≤ 2 / ((N : ℝ) + j i) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hden)
          (pow_le_pow_left₀ hden.le (hfloor i hi).1 2)
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by norm_num) (mul_pos (hqpos _) hden)
        rw [pow_two]
        exact mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) hden.le
  have hmass (k : ℕ) : (∑ i ∈ S with j i = k, b i) ≤ 2 * M := by
    apply absolute_bin_mass S u b hbin _ (filter_subset _ _) ((N : ℝ) + k)
    intro i hi
    obtain ⟨hiS, e⟩ := mem_filter.mp hi
    simpa only [e] using hfloor i hiS
  have hmap (i : ι) (hi : i ∈ S) : j i ∈ range L :=
    mem_range.mpr (Nat.lt_succ_of_le (le_sup hi))
  calc
    _ ≤ ∑ i ∈ S, b i * (2 * (q (j i) - q (j i + 1))) :=
      sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hbound i hi) (hb i hi)
    _ = ∑ k ∈ range L, (∑ i ∈ S with j i = k, b i) * (2 * (q k - q (k + 1))) :=
      sum_mul_eq_sum_fibers S _ j b (fun k ↦ 2 * (q k - q (k + 1))) hmap
    _ ≤ ∑ k ∈ range L, (2 * M) * (2 * (q k - q (k + 1))) := by
      apply sum_le_sum
      intro k _
      exact mul_le_mul_of_nonneg_right (hmass k) (by rw [hq]; positivity [hqpos k])
    _ = 4 * M * (q 0 - q L) := by
      simp only [← mul_assoc, show 2 * M * 2 = 4 * M by ring, ← mul_sum]
      rw [sum_range_sub']
    _ ≤ _ := by
      rw [show 4 * M / ((N : ℝ) - 1) = 4 * M * q 0 by simp [q, div_eq_mul_inv]]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by dsimp [q]; positivity [hqpos L]))
        (by positivity)

private theorem compact_envelope_sum {η : ℝ → ℝ} (hη : SmoothBump η)
    {R ε : ℝ} (hR : 2 * π < R) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ S ⊆ primeTerms n,
      (∀ i ∈ S, 2 * π ≤ |logOffset n i| ∧ |logOffset n i| < R) →
      (∑ i ∈ S, primeWeight η n i * lowEnvelopeProfile |logOffset n i|) ≤
        8 * (∫ r in (2 * π)..R, lowEnvelopeProfile r) + ε := by
  classical
  let a := 2 * π
  let δ := ε / (32 * (R - a))
  have ha : 0 < a := by dsimp [a]; positivity
  have hlen : 0 < R - a := sub_pos.mpr hR
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hcont : ContinuousOn lowEnvelopeProfile (Set.Icc a R) :=
    lowEnvelopeProfile_continuous.mono fun _ hr ↦ ha.trans_le hr.1
  obtain ⟨d, hd, hclose⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hcont) δ hδ
  obtain ⟨K, hK⟩ := exists_nat_gt (max 1 ((R - a) / d))
  have hK0 : 0 < (K : ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans hK.le)
  let w := (R - a) / K
  have hw : 0 < w := div_pos hlen hK0
  have hwd : w < d := (div_lt_iff₀ hK0).mpr (by
    have h := (div_lt_iff₀ hd).mp ((lt_of_le_of_lt (le_max_right _ _) hK))
    simpa only [mul_comm] using h)
  let x (k : ℕ) := a + (k : ℝ) * w
  let c (k : ℕ) := lowEnvelopeProfile (x k) + δ
  let C := ∑ k ∈ range K, c k
  let β := ε / (4 * (1 + C))
  have hc (k : ℕ) : 0 ≤ c k := add_nonneg (lowEnvelopeProfile_nonneg _) hδ.le
  have hC : 0 ≤ C := sum_nonneg fun k _ ↦ hc k
  have hβ : 0 < β := by dsimp [β]; positivity
  have hx0 : x 0 = a := by simp [x]
  have hxK : x K = R := by dsimp [x, w]; field_simp [hK0.ne']; ring
  have hxsucc (k : ℕ) : x (k + 1) = x k + w := by
    simp only [x, Nat.cast_add, Nat.cast_one]
    ring
  have hxmono : Monotone x := by
    intro i j hij
    have hij' : (i : ℝ) ≤ j := Nat.cast_le.mpr hij
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hij' hw.le)
  have hseg {k : ℕ} (hk : k < K) : Set.Icc (x k) (x (k + 1)) ⊆ Set.Icc a R := by
    intro r hr
    constructor
    · rw [← hx0]
      exact (hxmono (Nat.zero_le k)).trans hr.1
    · rw [← hxK]
      exact hr.2.trans (hxmono (Nat.succ_le_of_lt hk))
  have hosc {k : ℕ} (hk : k < K) {r : ℝ} (hr : r ∈ Set.Icc (x k) (x (k+1))) :
      |lowEnvelopeProfile (x k) - lowEnvelopeProfile r| ≤ δ := by
    have hxk : x k ∈ Set.Icc (x k) (x (k+1)) := ⟨le_rfl, hxmono (Nat.le_succ _)⟩
    have hdist : dist (x k) r < d := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr.1)]
      have h := hr.2
      rw [hxsucc] at h
      linarith only [h, hwd]
    simpa only [Real.dist_eq] using (hclose _ (hseg hk hxk) _ (hseg hk hr) hdist).le
  have hint (k : ℕ) (hk : k < K) :
      IntervalIntegrable lowEnvelopeProfile MeasureTheory.volume (x k) (x (k + 1)) := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le (hxmono (Nat.le_succ _))]
    exact hcont.mono (hseg hk)
  have hupper (k : ℕ) (hk : k < K) :
      w * c k ≤ (∫ r in x k..x (k + 1), lowEnvelopeProfile r) + 2 * δ * w := by
    have hle : (∫ _r : ℝ in x k..x (k + 1), c k - 2 * δ) ≤
        ∫ r in x k..x (k + 1), lowEnvelopeProfile r := by
      apply intervalIntegral.integral_mono_on (hxmono (Nat.le_succ _))
        (continuous_const.intervalIntegrable _ _) (hint k hk)
      intro r hr
      have h := (abs_le.mp (hosc hk hr)).2
      dsimp [c]
      linarith only [h]
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show x (k + 1) - x k = w by rw [hxsucc]; ring] at hle
    nlinarith only [hle]
  have hsum : w * C ≤ (∫ r in a..R, lowEnvelopeProfile r) + 2 * δ * (R - a) := by
    have hKw : (K : ℝ) * w = R - a := by dsimp [w]; field_simp [hK0.ne']
    calc
      w * C = ∑ k ∈ range K, w * c k := by
        change w * (∑ k ∈ range K, c k) = _
        rw [mul_sum]
      _ ≤ ∑ k ∈ range K,
          ((∫ r in x k..x (k + 1), lowEnvelopeProfile r) + 2 * δ * w) :=
        sum_le_sum fun k hk ↦ hupper k (mem_range.mp hk)
      _ = _ := by
        rw [sum_add_distrib, intervalIntegral.sum_integral_adjacent_intervals hint, hx0,
          hxK, sum_const, nsmul_eq_mul, card_range,
          show (K : ℝ) * (2 * δ * w) = 2 * δ * ((K : ℝ) * w) by ring, hKw]
  have hdec : 8 * (2 * δ * (R - a)) = ε / 2 := by dsimp [δ]; field_simp [hlen.ne']; ring
  have hround : 2 * β * C ≤ ε / 2 := by
    have h' : C / (1 + C) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    calc
      2 * β * C = (ε / 2) * (C / (1 + C)) := by
        dsimp [β]
        field_simp
        ring
      _ ≤ ε / 2 := mul_le_of_le_one_right (by positivity) h'
  have hR2 : 2 ≤ R := by linarith only [hR, pi_gt_three]
  filter_upwards [probe_bin_mass hη hR2 hw hβ] with n hbin
  intro S hS hrange
  let u := logOffset n
  let b := primeWeight η n
  let j (i : ℕ) := ⌊(|u i| - a) / w⌋₊
  have hj (i : ℕ) (hi : i ∈ S) : j i < K := by
    rw [Nat.floor_lt (div_nonneg (sub_nonneg.mpr (hrange i hi).1) hw.le)]
    apply (div_lt_iff₀ hw).mpr
    have h := (hrange i hi).2
    have hKw : (K : ℝ) * w = R - a := by dsimp [w]; field_simp [hK0.ne']
    change |u i| < R at h
    rw [hKw]
    linarith only [h]
  have hcell (i : ℕ) (hi : i ∈ S) : |u i| ∈ Set.Icc (x (j i)) (x (j i + 1)) := by
    have hl := Nat.floor_le (div_nonneg (sub_nonneg.mpr (hrange i hi).1) hw.le)
    have hh := Nat.lt_floor_add_one ((|u i| - a) / w)
    change (j i : ℝ) ≤ (|u i| - a) / w at hl
    change (|u i| - a) / w < (j i : ℝ) + 1 at hh
    simp only [Set.mem_Icc, x, Nat.cast_add, Nat.cast_one]
    exact ⟨by linarith only [(le_div_iff₀ hw).mp hl], by linarith only [(div_lt_iff₀ hw).mp hh]⟩
  have hmass (k : ℕ) : (∑ i ∈ S with j i = k, b i) ≤ 2 * (4 * w + β) := by
    refine absolute_bin_mass S u b (fun T hTS y hy ↦ hbin T (hTS.trans hS) y
      (fun i hi ↦ ⟨(hrange i (hTS hi)).2.le, hy i hi⟩)) _ (filter_subset _ _) (x k) ?_
    intro i hi
    obtain ⟨his, e⟩ := mem_filter.mp hi
    simpa only [Set.mem_Icc, e, hxsucc] using hcell i his
  calc
    _ ≤ ∑ i ∈ S, b i * c (j i) := by
      apply sum_le_sum
      intro i hi
      apply mul_le_mul_of_nonneg_left _ (hη.toBumpBounds.weight_nonneg n i)
      have h := (abs_le.mp (hosc (hj i hi) (hcell i hi))).1
      dsimp [c]
      linarith only [h]
    _ = ∑ k ∈ range K, (∑ i ∈ S with j i = k, b i) * c k :=
      sum_mul_eq_sum_fibers S _ j b c (fun i hi ↦ mem_range.mpr (hj i hi))
    _ ≤ ∑ k ∈ range K, (2 * (4 * w + β)) * c k :=
      sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hmass k) (hc k)
    _ = 8 * (w * C) + 2 * β * C := by rw [← mul_sum]; change _ * C = _; ring
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 8), hdec, hround]

/-- The documented low-cutoff cost, with any positive slack. The bound holds for all
sufficiently large anchors, including square intervals that contain primes. -/
theorem eventually_lowCutoffCost_le {η : ℝ → ℝ} (hη : SmoothBump η)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (∑ m ∈ primeTerms n, primeWeight η n m * max 0 (-lowKernel (logOffset n m))) ≤
        lowCutoffCost + ε := by
  classical
  let c := weight (1 / 2) / π
  have hc : 0 ≤ c := by
    unfold c weight
    exact div_nonneg (div_nonneg (sub_nonneg.mpr (cos_le_one _)) (by positivity)) pi_pos.le
  let δ := ε / (1 + c)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 * π) (1 + 16000 / δ))
  have hNπ : 2 * π < (N : ℝ) := (le_max_left _ _).trans_lt hN
  have hN2 : 2 ≤ N := by exact_mod_cast (show (2 : ℝ) ≤ N by linarith only [pi_gt_three, hNπ])
  have hNδ : 8000 / ((N : ℝ) - 1) ≤ δ / 2 := by
    have hp : 0 < (N : ℝ) - 1 := by linarith only [pi_gt_three, hNπ]
    have hlarge : 1 + 16000 / δ < (N : ℝ) := (le_max_right _ _).trans_lt hN
    apply (div_le_iff₀ hp).mpr
    have h := (div_lt_iff₀ hδ).mp (show 16000 / δ < (N : ℝ) - 1 by linarith only [hlarge])
    nlinarith only [h]
  have hscale : c * δ ≤ ε := by
    have h := (div_le_one (show 0 < 1 + c by positivity)).mpr (show c ≤ 1 + c by linarith)
    calc
      c * δ = ε * (c / (1 + c)) := by dsimp [δ]; ring
      _ ≤ ε := mul_le_of_le_one_right hε.le h
  have hcost : c * (8 * (1 / (2 * π))) = lowCutoffCost := by
    unfold c lowCutoffCost
    field_simp
    ring
  filter_upwards [compact_envelope_sum hη hNπ (show 0 < δ / 2 by positivity),
    eventually_frequency_mass, eventually_ge_atTop (1 : ℕ)] with n hcompact huniform hn
  let u := logOffset n
  let b := primeWeight η n
  let S := (primeTerms n).filter fun m ↦ 2 * π < |u m|
  let f (m : ℕ) := b m * lowEnvelopeProfile |u m|
  have hb (m : ℕ) : 0 ≤ b m := hη.toBumpBounds.weight_nonneg n m
  have hbin (T : Finset ℕ) (hT : T ⊆ S) (x : ℝ)
      (hx : ∀ i ∈ T, x ≤ u i ∧ u i ≤ x + 1) : (∑ i ∈ T, b i) ≤ 2000 := by
    have h := huniform η hη.le_one hη.support T
      (fun i hi ↦ (mem_Icc.mp (mem_filter.mp (hT hi)).1).1) 1 le_rfl
      (by simpa using (show 1 ≤ (n : ℝ) by exact_mod_cast hn)) x
    rw [filter_eq_self.mpr (by simpa only [u, div_one] using hx), div_one] at h
    exact h
  have hcore : (∑ m ∈ S with |u m| < (N : ℝ), f m) ≤
      8 * (1 / (2 * π)) + δ / 2 := by
    let T := S.filter (fun m ↦ |u m| < (N : ℝ))
    have hT : T ⊆ primeTerms n := (filter_subset _ _).trans (filter_subset _ _)
    have hrange (m : ℕ) (hm : m ∈ T) : 2 * π ≤ |u m| ∧ |u m| < (N : ℝ) := by
      obtain ⟨hmS, hright⟩ := mem_filter.mp hm
      have hleft : 2 * π < |u m| := (mem_filter.mp hmS).2
      exact ⟨hleft.le, hright⟩
    have h := hcompact T hT hrange
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left
      (integral_lowEnvelopeProfile_le hNπ.le) (by norm_num : (0 : ℝ) ≤ 8)) le_rfl)
  have htail : (∑ m ∈ S with ¬ |u m| < (N : ℝ), f m) ≤ δ / 2 := by
    apply le_trans (tail_envelope_sum _ u b hN2 (fun m _ ↦ hb m) (by norm_num)
      (fun T hT ↦ hbin T (hT.trans (filter_subset _ _)))
      (fun m hm ↦ le_of_not_gt (mem_filter.mp hm).2))
    simpa only [show 4 * (2000 : ℝ) = 8000 by norm_num] using hNδ
  have hsplit : (∑ m ∈ S, f m) ≤ 8 * (1 / (2 * π)) + δ := by
    rw [← sum_filter_add_sum_filter_not S (fun m ↦ |u m| < (N : ℝ)) f]
    linarith only [hcore, htail]
  have henvelope :
      (∑ m ∈ primeTerms n, b m * lowKernelEnvelope (u m)) = c * ∑ m ∈ S, f m := by
    unfold S
    rw [mul_sum, sum_filter]
    apply sum_congr rfl
    intro m _
    unfold lowKernelEnvelope
    split_ifs with hm
    · simp only [f, c, lowEnvelopeProfile, sq_abs]
      rw [show |u m| / 2 = |(1 / 2 : ℝ) * u m| by rw [abs_mul]; norm_num; ring, cos_abs]
      ring
    · rw [mul_zero]
  calc
    _ ≤ ∑ m ∈ primeTerms n, b m * lowKernelEnvelope (u m) :=
      sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (lowKernel_negativePart_le_envelope _) (hb m)
    _ = c * ∑ m ∈ S, f m := henvelope
    _ ≤ c * (8 * (1 / (2 * π)) + δ) := mul_le_mul_of_nonneg_left hsplit hc
    _ ≤ _ := by rw [mul_add, hcost]; exact add_le_add le_rfl hscale

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_lowCutoffCost_le' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_lowCutoffCost_le
