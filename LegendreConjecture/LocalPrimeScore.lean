module

public import LegendreConjecture.LogarithmicTail
import LegendreConjecture.KernelContinuity
import LegendreConjecture.LocalPrimeWeight
import LegendreConjecture.LocalPowers
import all LegendreConjecture.KernelMass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite sum on the ordinary prime lattice, with the offset measured in units of n. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter Finset Real

/-- The same translate of the kernel is used for each prime. -/
@[expose] noncomputable def localPrimeScore (n : ℕ) (H : ℝ) : ℝ :=
  ∑ p ∈ (localTerms n H).filter Nat.Prime, fullKernel (linearOffset n p)

theorem mem_localTerms {n m : ℕ} {H : ℝ} (hH : 2 ≤ H) (hn : 100 * H ≤ (n : ℝ)) :
    m ∈ localTerms n H ↔ 1 ≤ m ∧ |(m : ℝ) - squareCenter n| ≤ H * n := by
  have hn0 : 0 < (n : ℝ) := by linarith
  rw [localTerms,mem_filter,primeTerms,mem_Icc,linearOffset,abs_div,
    abs_of_pos hn0,div_le_iff₀ hn0]
  refine ⟨fun h ↦ ⟨h.1.1,h.2⟩,fun h ↦ ⟨⟨h.1,?_⟩,h.2⟩⟩
  have hx : 0 < squareCenter n := by unfold squareCenter; positivity
  have hu : (m : ℝ) ≤ 2 * squareCenter n := by
    have := (abs_le.mp h.2).2
    unfold squareCenter at *
    nlinarith
  rw [← Nat.ceil_natCast (R := ℝ) m]
  apply Nat.ceil_mono
  rw [exp_add,exp_log hx]
  exact hu.trans (by nlinarith [exp_one_gt_d9])

private theorem local_prime_card {n : ℕ} {H : ℝ} (hH : 2 ≤ H) (hn : 100 * H ≤ (n : ℝ)) :
    (((localTerms n H).filter Nat.Prime).card : ℝ) ≤ 3 * H * n := by
  let S := (localTerms n H).filter Nat.Prime
  by_cases h : S.Nonempty
  swap
  · change (S.card : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    have : 0 < H := by linarith
    positivity
  let a := S.min' h
  let b := S.max' h
  have hs : S ⊆ Icc a b := fun m hm ↦ mem_Icc.mpr ⟨min'_le _ _ hm, le_max' _ _ hm⟩
  have hab : a ≤ b := min'_le _ _ (max'_mem _ _)
  have he : S.card + a ≤ b + 1 := by
    have hc := card_le_card hs
    rw [Nat.card_Icc] at hc
    omega
  have hu : (S.card : ℝ) + a ≤ b + 1 := by exact_mod_cast he
  have hd (m : ℕ) (hm : m ∈ S) :=
    abs_le.mp ((mem_localTerms hH hn).mp (mem_filter.mp hm).1).2
  change (S.card : ℝ) ≤ _
  linarith only [hu, (hd a (min'_mem _ _)).1,(hd b (max'_mem _ _)).2,
    show 1 ≤ H * n by nlinarith]

private theorem approximate_local_signal {η : ℝ → ℝ} (hη : SmoothBump η) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ H : ℝ, 2 ≤ H → 100 * H ≤ n →
      |localSignal η n H - (2 * log n / n) * localPrimeScore n H| ≤
        (K * H^3 * log n + 1000 * H * (log n)^2) / n := by
  obtain ⟨C,hC,hw⟩ := local_prime_weight hη
  let A := C + 20000
  have ha : 0 < A := by unfold A; linarith
  refine ⟨3*A,by positivity,?_⟩
  filter_upwards [hw] with n hn
  intro H hH hsize
  have hH0 : 0 < H := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  have hl : 0 < log n := log_pos (by linarith)
  have hC0 : 0 ≤ C := by linarith
  let S := localTerms n H
  let w := 2 * log n / n
  let f := fun p ↦ primeWeight η n p * fullKernel (logOffset n p)
  have hp (p : ℕ) (h : p ∈ S.filter Nat.Prime) :
      |f p - w * fullKernel (linearOffset n p)| ≤ A * H^2 * log n / n^2 := by
    obtain ⟨hm,hpr⟩ := mem_filter.mp h
    obtain ⟨hpos,hwin⟩ := (mem_localTerms hH hsize).mp hm
    obtain ⟨hoff,herr⟩ := (linear_offset_control hpos hH hsize).2 (mem_filter.mp hm).2
    have hw' := hn p H hpr hH hsize hwin hoff
    have hk := (fullKernel_lipschitz _ _).trans (mul_le_mul_of_nonneg_left herr
      (by norm_num : (0:ℝ) ≤ 100))
    rw [show f p - w * fullKernel (linearOffset n p) =
      (primeWeight η n p - w) * fullKernel (logOffset n p) +
        w * (fullKernel (logOffset n p) - fullKernel (linearOffset n p)) by unfold f; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (show 0 < w by unfold w; positivity)]
    refine (add_le_add (mul_le_mul hw' (abs_fullKernel_le_one _) (abs_nonneg _)
      (by positivity)) (mul_le_mul_of_nonneg_left hk (by unfold w; positivity))).trans ?_
    unfold A w
    field_simp
    nlinarith
  have he : |(∑ p ∈ S.filter Nat.Prime, f p) - w * localPrimeScore n H| ≤
      3*A * H^3 * log n / n := by
    rw [localPrimeScore,mul_sum]
    change |(∑ p ∈ S.filter Nat.Prime, f p) -
      ∑ p ∈ S.filter Nat.Prime, w * fullKernel (linearOffset n p)| ≤ _
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hp).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (local_prime_card hH hsize) (by positivity)).trans_eq ?_
    field_simp
  have hpp := local_nonprime_mass hη.toBumpBounds hH hsize (S.filter fun m ↦ ¬ m.Prime)
    (fun m hm ↦ ⟨(mem_filter.mp hm).2,
      ((mem_localTerms hH hsize).mp (mem_filter.mp hm).1).2⟩)
  change |(∑ p ∈ S, f p) - w * localPrimeScore n H| ≤ _
  rw [← sum_filter_add_sum_filter_not S Nat.Prime,add_sub_right_comm, add_div]
  exact (abs_add_le _ _).trans (add_le_add he hpp)

theorem local_prime_score_error {η : ℝ → ℝ} (hη : SmoothBump η)
    {D ε : ℝ} (hd : 1 ≤ D) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      |localSignal η n (D * log n) - (2 * log n / n) * localPrimeScore n (D * log n)| ≤
        ε / (log n)^3 := by
  obtain ⟨K,hK,h⟩ := approximate_local_signal hη
  have hd0 : 0 < D := by linarith
  filter_upwards [h,eventual_log_window hd,
    eventually_log_power_le 7 (show 0 < 2 * K * D^3 / ε by positivity),
    eventually_log_power_le 6 (show 0 < 2000 * D / ε by positivity)]
    with n hn hs h7 h6
  have hl : 0 < log n := by linarith [hs.1]
  have hn0 : 0 < (n : ℝ) := by linarith [hs.2.1,hs.2.2]
  refine (hn _ (by linarith [hs.2.1]) hs.2.2).trans ?_
  field_simp at h7 h6 ⊢
  linarith only [h7,h6]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.mem_localTerms' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.mem_localTerms

/-- info: 'LegendreConjecture.OneSidedZeros.local_prime_score_error' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.local_prime_score_error
