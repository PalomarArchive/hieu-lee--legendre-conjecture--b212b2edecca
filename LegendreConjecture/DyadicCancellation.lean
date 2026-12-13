module

public import LegendreConjecture.ZeroBands
public import LegendreConjecture.CutoffNormalization
import LegendreConjecture.CutoffGrid
import LegendreConjecture.CosinePeakCount
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A maximal estimate for actual zeta-zero sums, uniform in the cutoff.
The bound on the number of exceptional anchors does not exclude isolated ones. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Real Filter Finset ExactCosineCriterion

private theorem fixed_peaks {N : ℕ} (hN : 1 ≤ N) {B δ : ℝ} (hB : 1 ≤ B)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (h : UnitMass (32 * N) B)
    (S : Finset ℕ) (hS : S ⊆ Ico N (2 * N)) (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ 32 * N) :
    ((S.filter fun n ↦ δ * N / 2 ≤ |C n v|).card : ℝ) ≤ 1000000000 * (B / δ) ^ 3 := by
  have hsub := positiveZeros_mono hv'
  have hmass : (∑ z ∈ positiveZeros v, zeroMass z) ≤ 33 * N * B := by
    have hvz (z : ℂ) (hz : z ∈ positiveZeros v) : 0 ≤ z.im ∧ z.im ≤ v := by
      obtain ⟨_,hi,hu⟩ := mem_positiveZeros.mp hz
      exact ⟨hi.le, hu⟩
    have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
    apply (h.band (by linarith : 0 ≤ B) _ hsub hv hvz).trans
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  refine cosine_peak_count (positiveZeros v) zeroMass Complex.im hN hB hd hd1
    (fun z _ ↦ zeroMass_nonneg z) ?_ (h _ hsub) hmass _ ((filter_subset _ _).trans hS) ?_
  · intro z hz
    obtain ⟨_,hi,hu⟩ := mem_positiveZeros.mp hz
    rw [abs_of_pos hi]
    exact hu.trans hv'
  · intro n hn
    have ht := (mem_filter.mp hn).2
    unfold C at ht
    simp_rw [mul_comm _ (log (squareCenter n))] at ht
    exact ht

theorem maximal_peaks {N : ℕ} (hN : 1 ≤ N) {B δ : ℝ} (hB : 1 ≤ B)
    (hd : 0 < δ) (hd1 : δ ≤ 1) (h : UnitMass (32 * N) B)
    (hscale : 4 * B ≤ δ * N) (S : Finset ℕ) (hS : S ⊆ Ico N (2 * N))
    (hbig : ∀ n ∈ S, ∃ v : ℝ, 0 ≤ v ∧ v ≤ 32 * N ∧ δ * N ≤ |C n v|) :
    (S.card : ℝ) ≤ 129000000000 * (B / δ)^4 := by
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  refine (cutoff_grid S C hn hB hd hd1 hscale
    (fun n _ v w _ hvw hw ↦ h.increment (by linarith) n v w hvw hw)
    (fixed_peaks hN hB hd hd1 h S hS) hbig).trans_eq ?_
  ring

private theorem eventually_unitMass :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ N : ℕ in atTop,
      1 ≤ A * log N ∧ UnitMass (32 * N) (A * log N) := by
  obtain ⟨K,hK,h⟩ := unitMass_logarithmic
  refine ⟨43 * K, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with N hn
  have hn' : 3 ≤ (N : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (N : ℝ) := by linarith
  have hl : 1 ≤ log N := (le_log_iff_exp_le hn0).mpr (exp_one_lt_three.le.trans hn')
  refine ⟨one_le_mul_of_one_le_of_one_le (by linarith) hl, ?_⟩
  intro S hS x
  apply (h (32 * N) (by positivity) S hS x).trans
  rw [mul_comm 43 K, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ K)
  have hle : log (32 * N + 10) ≤ log (42 * (N : ℝ)) :=
    log_le_log (by positivity) (by linarith)
  rw [log_mul (by norm_num) hn0.ne'] at hle
  linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 42)]

/-- For any fixed tolerance, outside at most O(log⁴ N) anchors in [N,2N),
the absolute cosine sum stays below δN for **every** real cutoff up to 32N. -/
theorem dyadic_cancellation {δ : ℝ} (hd : 0 < δ) (hd1 : δ ≤ 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ S ⊆ Ico N (2 * N),
      (∀ n ∈ S, ∃ v : ℝ, 0 ≤ v ∧ v ≤ 32 * N ∧ δ * N ≤ |C n v|) →
      (S.card : ℝ) ≤ K * (log N)^4 := by
  obtain ⟨A,hA,ha⟩ := eventually_unitMass
  have hA0 : 0 < A := by linarith
  refine ⟨129000000000 * (A / δ)^4, by positivity, ?_⟩
  have hlog := (isLittleO_log_rpow_atTop (show 0 < (1 : ℝ) by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop)
  filter_upwards [ha, eventually_ge_atTop (1 : ℕ),
    hlog.def (show 0 < δ / (4 * A) by positivity)] with N hN hn hl
  intro S hS hbig
  have hscale : 4 * (A * log N) ≤ δ * N := by
    simp only [Function.comp_apply, rpow_one, norm_eq_abs, abs_of_nonneg (log_natCast_nonneg _),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] at hl
    field_simp at hl
    linarith
  exact (maximal_peaks hn hN.1 hd hd1 hN.2 hscale S hS hbig).trans_eq (by ring)

/-- One exceptional set per block suffices even when the tolerance shrinks.
Outside this set the normalized error is at most 1/log N simultaneously at all cutoffs. -/
theorem dyadic_cancellation_rate :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∃ E ⊆ Ico N (2 * N),
      (E.card : ℝ) ≤ K * log N ^ 8 ∧
        ∀ n ∈ Ico N (2 * N), n ∉ E → ∀ t ∈ Set.Icc (0 : ℝ) (2 * π),
          |zeroSignal n t| ≤ 1 / log N := by
  classical
  obtain ⟨A,hA,ha⟩ := eventually_unitMass
  have hA0 : 0 < A := by linarith
  refine ⟨129000000000 * A^4, by positivity, ?_⟩
  have hlog := (isLittleO_log_rpow_rpow_atTop 2 (show 0 < (1 : ℝ) by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop)
  filter_upwards [ha, eventually_ge_atTop (3 : ℕ),
    hlog.def (show 0 < 1 / (4 * A) by positivity)] with N hN hn hl
  have hn3 : 3 ≤ (N : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (N : ℝ) := by linarith
  have hl1 : 1 ≤ log N := (le_log_iff_exp_le hn0).mpr (exp_one_lt_three.le.trans hn3)
  have hl0 : 0 < log N := by linarith
  let δ := 1 / log N
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := div_le_self zero_le_one hl1
  have hscale : 4 * (A * log N) ≤ δ * N := by
    simp only [Function.comp_apply, rpow_one, rpow_two, norm_eq_abs, abs_sq,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)] at hl
    unfold δ
    field_simp at hl ⊢
    linarith
  let E := (Ico N (2 * N)).filter fun n ↦ ∃ v : ℝ, 0 ≤ v ∧ v ≤ 32 * N ∧ δ * N ≤ |C n v|
  have hs : E ⊆ Ico N (2 * N) := filter_subset _ _
  refine ⟨E, hs, ?_, ?_⟩
  · apply (maximal_peaks (by omega) hN.1 hd hd1 hN.2 hscale E hs
      (fun _ hm ↦ (mem_filter.mp hm).2)).trans_eq
    unfold δ
    rw [one_div, div_inv_eq_mul]
    ring
  intro n hmem hgood t ht
  apply le_of_not_gt
  intro hlarge
  exact hgood (mem_filter.mpr ⟨hmem, t * height n,
    raw_large_of_cutoff (by omega) hmem ht hd.le hlarge⟩)

open scoped Classical in
/-- A bad anchor has at least one exceptional cutoff in the original one-sided test. -/
noncomputable def exceptionalAnchors (N : ℕ) : Finset ℕ :=
  (Ico N (2 * N)).filter (fun n ↦ (exceptional (zeroSignal n)).Nonempty)

theorem exceptionalAnchors_bound :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
      ((exceptionalAnchors N).card : ℝ) ≤ K * (log N)^4 := by
  classical
  obtain ⟨K,hK,h⟩ := dyadic_cancellation (by norm_num : 0 < (1 / 16 : ℝ)) (by norm_num)
  refine ⟨K,hK,?_⟩
  filter_upwards [h, eventually_ge_atTop (1 : ℕ)] with N he hn
  apply he _ (filter_subset _ _)
  intro n hm
  obtain ⟨hmem,t,ht⟩ := mem_filter.mp hm
  exact ⟨t * height n, raw_large_of_exceptional hn hmem ht⟩

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.dyadic_cancellation' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.dyadic_cancellation

/-- info: 'LegendreConjecture.OneSidedZeros.exceptionalAnchors_bound' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.exceptionalAnchors_bound

/-- info: 'LegendreConjecture.OneSidedZeros.dyadic_cancellation_rate' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.dyadic_cancellation_rate
