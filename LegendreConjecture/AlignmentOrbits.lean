module

public import LegendreConjecture.MovingEnergyControl
public import LegendreConjecture.HalfIntegerWindow
import all LegendreConjecture.WindowEnergy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Window estimates for the half-integer translates of the actual prime and zero signals. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open Real Finset Filter MeasureTheory intervalIntegral

/-- The zero-side signal with the constant term retained. -/
def alignmentSignal (n : ℕ) (t : ℝ) : ℝ :=
  1 - 2 * (ExactCosineCriterion.C n (t * height n) / height n)

/-- A single odd translate of the normalized cutoff. -/
def alignmentPeriod (n : ℕ) : ℝ := 2 * π * squareCenter n / height n

theorem alignmentPeriod_pos (n : ℕ) : 0 < alignmentPeriod n := by
  unfold alignmentPeriod squareCenter height
  positivity

/-- The same translate in the original, unnormalized zero cutoff. -/
theorem alignmentPeriod_raw_cutoff (n k : ℕ) (t : ℝ) :
    (t + (k : ℝ) * alignmentPeriod n) * height n =
      t * height n + 2 * π * (k : ℝ) * squareCenter n := by
  have hT : height n ≠ 0 := by unfold height; positivity
  unfold alignmentPeriod
  field_simp

private theorem center_pos (n : ℕ) : 0 < squareCenter n := by
  unfold squareCenter
  positivity

private theorem height_pos (n : ℕ) : 0 < height n := by
  unfold height
  positivity

private theorem center_half_integer (n : ℕ) :
    squareCenter n = ((n * (n + 1) : ℕ) : ℝ) + 1 / 2 := by
  push_cast
  unfold squareCenter
  ring

private theorem center_le_height_sq (n : ℕ) : squareCenter n ≤ height n ^ 2 := by
  unfold squareCenter height
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem offset_eq_log_div {n m : ℕ} (hm : 0 < m) :
    logOffset n m = height n * log ((m : ℝ) / squareCenter n) := by
  rw [logOffset, log_div (Nat.cast_ne_zero.mpr hm.ne') (center_pos _).ne']

private theorem offset_ne_zero {n m : ℕ} (hm : 0 < m) : logOffset n m ≠ 0 := by
  intro hz
  have heq : log (m : ℝ) = log (squareCenter n) := sub_eq_zero.mp
    ((mul_eq_zero.mp hz).resolve_left (height_pos _).ne')
  have hx := (log_injOn_pos (Nat.cast_pos.mpr hm) (center_pos n)) heq
  rw [center_half_integer] at hx
  have he : 2 * m = 2 * (n * (n + 1)) + 1 := by
    exact_mod_cast (show 2 * (m : ℝ) = 2 * ((n * (n + 1) : ℕ) : ℝ) + 1 by linarith)
  omega

/-- Terms in the closed logarithmic support of the bump. -/
def alignmentTerms (n : ℕ) : Finset ℕ :=
  (primeTerms n).filter (fun m : ℕ ↦ |log (m : ℝ) - log (squareCenter n)| ≤ 1)

/-- The supported terms can be written with the ordinary sine quotient,
since a half-integer center has no integral frequency zero. -/
theorem primeSignal_eq_supported_sum {η : ℝ → ℝ} (hη : BumpBounds η) (n : ℕ) (t : ℝ) :
    primeSignal η n t =
      ∑ m ∈ alignmentTerms n,
        primeWeight η n m * sin (t * logOffset n m) / (π * logOffset n m) := by
  unfold primeSignal alignmentTerms
  rw [← sum_filter_add_sum_filter_not (primeTerms n)
    (fun m : ℕ ↦ |log (m : ℝ) - log (squareCenter n)| ≤ 1)]
  rw [sum_eq_zero (s := (primeTerms n).filter (fun m : ℕ ↦
    ¬ |log (m : ℝ) - log (squareCenter n)| ≤ 1)) (f := fun m ↦
      primeWeight η n m * kernel (logOffset n m) t) (fun m hm ↦ by
    have hz := hη.support _ (le_of_lt (lt_of_not_ge (mem_filter.mp hm).2))
    simp [primeWeight, hz]), add_zero]
  apply sum_congr rfl
  intro m hm
  have hm0 : 0 < m := (mem_Icc.mp (mem_filter.mp hm).1).1
  rw [kernel_eq_sin_div (offset_ne_zero hm0), mul_div_assoc]

/-- The sharp approximation with a logarithmic error at moving cutoffs. -/
theorem alignment_sharp_error (rh : RiemannHypothesis) {η : ℝ → ℝ} (hη : SmoothBump η) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 4 ≤ n → ∀ t : ℝ, 1 / 2 ≤ t →
      |alignmentSignal n t - primeSignal η n t| ≤
        K * log (t * height n + 10) / height n := by
  obtain ⟨K, hK, h⟩ := sharpResidual_moving_bound_of_rh rh hη
  refine ⟨K, hK, fun n hn t ht ↦ ?_⟩
  convert h n hn t ht using 2
  unfold alignmentSignal sharpResidual
  ring

/-- The normalized second moment of a real window. -/
def alignmentEnergy (f : ℝ → ℝ) (a L : ℝ) : ℝ :=
  (∫ t in a..a + L, f t ^ 2) / L

/-- The normalized signed mean of a real window. -/
def alignmentMean (f : ℝ → ℝ) (a L : ℝ) : ℝ :=
  (∫ t in a..a + L, f t) / L

private theorem alignmentSignal_on {n : ℕ} {t right : ℝ} (ht : t ≤ right) :
    alignmentSignal n t = 1 - 2 * zeroSignalThrough n right t := by
  rw [alignmentSignal, zeroSignalThrough_eq_raw n ht]

private theorem tent_trig_energy {ι : Type*} (S : Finset ι) (b u d : ι → ℝ)
    (hb : ∀ i ∈ S, 0 ≤ b i) {R B : ℝ} (hR : 1 ≤ R) (hB : 0 ≤ B)
    (hbin : ∀ x : ℝ, (∑ i ∈ S with x ≤ u i ∧ u i ≤ x + 1 / R, b i) ≤ B / R)
    (a L : ℝ) (hL : R ≤ L) :
    (∫ t in a..a + L, (∑ i ∈ S, b i * d i * cos (t * u i)) ^ 2 +
      (∑ i ∈ S, b i * d i * sin (t * u i)) ^ 2) ≤
        L * (40 * B / R) * ∑ i ∈ S, b i * d i ^ 2 := by
  let c := a + L / 2
  let w := tentWeight c L
  let F (t : ℝ) := (∑ i ∈ S, b i * d i * cos (t * u i)) ^ 2 +
    (∑ i ∈ S, b i * d i * sin (t * u i)) ^ 2
  have hL0 : 0 < L := (zero_lt_one.trans_le hR).trans_le hL
  have hF : Continuous F := by dsimp [F]; fun_prop
  have hFn (t : ℝ) : 0 ≤ F t := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hw : Continuous w := continuous_tentWeight c L
  have hWF := hw.mul hF
  calc
    _ = ∫ t in a..a + L, F t := rfl
    _ ≤ ∫ t in a..a + L, w t * F t := by
      apply integral_mono_on (by linarith) (hF.intervalIntegrable _ _) (hWF.intervalIntegrable _ _)
      intro t ht
      exact le_mul_of_one_le_left (hFn t) (one_le_tentWeight hL0
        ⟨by dsimp [c]; linarith [ht.1], by dsimp [c]; linarith [ht.2]⟩)
    _ ≤ ∫ t in c - L..c + L, w t * F t := by
      apply integral_mono_interval (by dsimp [c]; linarith) (by linarith) (by dsimp [c]; linarith)
      · exact Eventually.of_forall fun t ↦ mul_nonneg (tentWeight_nonneg c L t) (hFn t)
      · exact hWF.intervalIntegrable _ _
    _ ≤ _ := weighted_trig_moment_le S b u d w hw _ hb
      (tent_rows_of_bins S b u hb hR hB hbin a L hL)

private theorem central_mass {ι : Type*} (S : Finset ι) (b u : ι → ℝ)
    (hb : ∀ i ∈ S, 0 ≤ b i) {r B : ℝ}
    (hbin : ∀ x : ℝ, (∑ i ∈ S with x ≤ u i ∧ u i ≤ x + r, b i) ≤ B * r) :
    (∑ i ∈ S with |u i| ≤ r, b i) ≤ 2 * B * r := by
  let I := S.filter fun i ↦ |u i| ≤ r
  rw [← sum_filter_add_sum_filter_not I (fun i ↦ u i ≤ 0)]
  have hle (T : Finset ι) (x : ℝ)
      (hT : T ⊆ S.filter (fun i ↦ x ≤ u i ∧ u i ≤ x + r)) :
      (∑ i ∈ T, b i) ≤ B * r := by
    exact (sum_le_sum_of_subset_of_nonneg hT
      (fun i hi _ ↦ hb i (mem_filter.mp hi).1)).trans (hbin x)
  have hleft : (∑ i ∈ I with u i ≤ 0, b i) ≤ B * r := by
    apply hle _ (-r)
    intro i hi
    obtain ⟨hi, hneg⟩ := mem_filter.mp hi
    obtain ⟨hi, hu⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, (abs_le.mp hu).1, by linarith⟩
  have hright : (∑ i ∈ I with ¬ u i ≤ 0, b i) ≤ B * r := by
    apply hle _ 0
    intro i hi
    obtain ⟨hi, hpos⟩ := mem_filter.mp hi
    obtain ⟨hi, hu⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, by linarith, by simpa using (abs_le.mp hu).2⟩
  linarith

private theorem tail_inverse_square {ι : Type*} (S : Finset ι) (b u : ι → ℝ)
    (hb : ∀ i ∈ S, 0 ≤ b i) {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (hbin : ∀ x : ℝ, (∑ i ∈ S with x ≤ u i ∧ u i ≤ x + r, b i) ≤ B * r) :
    (∑ i ∈ S with r < |u i|, b i / u i ^ 2) ≤ 4 * B / r := by
  let U := S.filter fun i ↦ r < |u i|
  have hmass := exterior_mass_of_bins U b (fun i ↦ u i / r)
    (fun i hi ↦ hb i (mem_filter.mp hi).1) (show 0 ≤ B * r by positivity)
    (fun x ↦ by
      refine (sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ ↦ hb i (mem_filter.mp hi).1)).trans
        (hbin (x * r))
      intro i hi
      obtain ⟨hi, hx, hx'⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (le_div_iff₀ hr).mp hx,
        by simpa only [add_mul, one_mul] using (div_le_iff₀ hr).mp hx'⟩)
    (fun i hi ↦ by
      rw [abs_div, abs_of_pos hr, lt_div_iff₀ hr, one_mul]
      exact (mem_filter.mp hi).2)
  have heq : (∑ i ∈ U, b i / (u i / r) ^ 2) =
      r ^ 2 * ∑ i ∈ U, b i / u i ^ 2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [div_pow, div_div_eq_mul_div]
    ring
  rw [heq] at hmass
  change (∑ i ∈ U, b i / u i ^ 2) ≤ _
  apply (le_div_iff₀ hr).2
  exact le_of_mul_le_mul_left (by nlinarith only [hmass]) hr

private theorem coefficient_mass {ι : Type*} (S : Finset ι) (b u d : ι → ℝ)
    (hb : ∀ i ∈ S, 0 ≤ b i) {r B : ℝ} (hr : 0 < r) (hB : 0 ≤ B)
    (hbin : ∀ x : ℝ, (∑ i ∈ S with x ≤ u i ∧ u i ≤ x + r, b i) ≤ B * r)
    (hd₁ : ∀ i ∈ S, |d i| ≤ 2 * (1 / r ^ 2) * |u i|)
    (hd₂ : ∀ i ∈ S, |d i| ≤ 2 / |u i|) :
    (∑ i ∈ S, b i * d i ^ 2) ≤ 24 * B / r := by
  let I := S.filter (fun i ↦ |u i| ≤ r)
  let E := S.filter (fun i ↦ r < |u i|)
  have hI : (∑ i ∈ I, b i * d i ^ 2) ≤ (2 / r) ^ 2 * (2 * B * r) := by
    calc
      _ ≤ (∑ i ∈ I, b i) * (2 / r) ^ 2 := by
        rw [sum_mul]
        apply sum_le_sum
        intro i hi
        obtain ⟨hi, hir⟩ := mem_filter.mp hi
        apply mul_le_mul_of_nonneg_left _ (hb i hi)
        rw [← sq_abs (d i)]
        apply pow_le_pow_left₀ (abs_nonneg _)
        calc
          |d i| ≤ 2 * (1 / r ^ 2) * |u i| := hd₁ i hi
          _ ≤ 2 * (1 / r ^ 2) * r := mul_le_mul_of_nonneg_left hir (by positivity)
          _ = 2 / r := by field_simp
      _ ≤ (2 * B * r) * (2 / r) ^ 2 :=
        mul_le_mul_of_nonneg_right (central_mass S b u hb hbin) (sq_nonneg _)
      _ = _ := mul_comm _ _
  have hE : (∑ i ∈ E, b i * d i ^ 2) ≤ 4 * (4 * B / r) := by
    calc
      _ ≤ 4 * ∑ i ∈ E, b i / u i ^ 2 := by
        rw [mul_sum]
        apply sum_le_sum
        intro i hi
        have hiS := (mem_filter.mp hi).1
        calc
          _ = b i * |d i| ^ 2 := by rw [sq_abs]
          _ ≤ b i * (2 / |u i|) ^ 2 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (hd₂ i hiS) _) (hb i hiS)
          _ = _ := by rw [div_pow, sq_abs]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (tail_inverse_square S b u hb hr hB hbin) (by norm_num)
  rw [← sum_filter_add_sum_filter_not S (fun i ↦ |u i| ≤ r)]
  simp only [not_le]
  change (∑ i ∈ I, b i * d i ^ 2) + (∑ i ∈ E, b i * d i ^ 2) ≤ _
  refine (add_le_add hI hE).trans_eq ?_
  field_simp
  ring

private theorem half_integer_coeff_bounds {n m : ℕ} (hm : 0 < m)
    (hz : |log (m : ℝ) - log (squareCenter n)| ≤ 1) (k : ℕ) :
    let u := logOffset n m
    let v := ((k : ℝ) * alignmentPeriod n) * u
    (∀ x ∈ ({cos v - (-1 : ℝ) ^ k, sin v} : Set ℝ),
      |x / (π * u)| ≤ 2 * (k : ℝ) * |u| ∧ |x / (π * u)| ≤ 2 / |u|) := by
  intro u v x hx
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hz' : |log ((m : ℝ) / (((n * (n + 1) : ℕ) : ℝ) + 1 / 2))| ≤ 1 := by
    rw [← center_half_integer, log_div hmR (center_pos n).ne']
    exact hz
  have hx' : ((n * (n + 1) : ℕ) : ℝ) + 1 / 2 ≤ height n ^ 2 := by
    rw [← center_half_integer]
    exact center_le_height_sq n
  have hc := OrbitResonance.abs_cos_half_integer_shift_sub_le _ m k (height n)
    (height_pos n) hm hx' hz' 0
  have hs := OrbitResonance.abs_sin_half_integer_shift_sub_le _ m k (height n)
    (height_pos n) hm hx' hz' 0
  simp only [zero_add, zero_mul, cos_zero, sin_zero, mul_one, mul_zero, sub_zero] at hc hs
  rw [← center_half_integer, ← offset_eq_log_div hm] at hc hs
  have hb₁ : |x| ≤ 2 * π * (k : ℝ) * u ^ 2 := by
    rcases hx with h | h
    · change x = cos v - (-1 : ℝ) ^ k at h
      simpa only [h, v, u, alignmentPeriod] using hc
    · change x = sin v at h
      simpa only [h, v, u, alignmentPeriod] using hs
  have hb₂ : |x| ≤ 2 := by
    rcases hx with h | h
    · change x = cos v - (-1 : ℝ) ^ k at h
      rw [h]
      exact (abs_sub _ _).trans (by rw [abs_neg_one_pow]; linarith [abs_cos_le_one v])
    · change x = sin v at h
      rw [h]
      exact (abs_sin_le_one v).trans (by norm_num)
  have hu : 0 < |u| := abs_pos.mpr (offset_ne_zero hm)
  rw [abs_div, abs_mul, abs_of_pos pi_pos]
  constructor
  · apply (div_le_iff₀ (mul_pos pi_pos hu)).2
    calc
      |x| ≤ 2 * π * (k : ℝ) * u ^ 2 := hb₁
      _ = 2 * (k : ℝ) * |u| * (π * |u|) := by rw [← sq_abs u]; ring
  · calc
      _ ≤ 2 / (π * |u|) := div_le_div_of_nonneg_right hb₂ (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hu
        (le_mul_of_one_le_left hu.le (by linarith [pi_gt_three]))

private theorem bounds_at_radius {n : ℕ} {η : ℝ → ℝ} (S : Finset ℕ)
    (hfreq : ∀ R : ℝ, 1 ≤ R → R ^ 2 ≤ n → ∀ x : ℝ,
      (∑ m ∈ S with x ≤ logOffset n m ∧ logOffset n m ≤ x + 1 / R,
        primeWeight η n m) ≤ 2000 / R)
    {r : ℝ} (hr : 0 < r) (hru : r ≤ 1) (hrn : (1 / r) ^ 2 ≤ n) :
    ∀ x : ℝ, (∑ m ∈ S with x ≤ logOffset n m ∧ logOffset n m ≤ x + r,
      primeWeight η n m) ≤ 2000 * r := by
  have hscale : 1 ≤ 1 / r := (le_div_iff₀ hr).2 (by simpa using hru)
  simpa only [one_div_div, div_div_eq_mul_div, mul_one, one_mul, div_one] using
    hfreq (1 / r) hscale hrn

private theorem scaled_alternation {n : ℕ} {η : ℝ → ℝ}
    (hη : BumpBounds η) (S : Finset ℕ) (hp : ∀ m ∈ S, 1 ≤ m)
    (hz : ∀ m ∈ S, |log (m : ℝ) - log (squareCenter n)| ≤ 1)
    (k : ℕ) (a L R r : ℝ) (hR : 1 ≤ R) (hRL : R ≤ L) (hr : 0 < r)
    (hkr : (k : ℝ) = 1 / r ^ 2)
    (hbin : ∀ x : ℝ, (∑ m ∈ S with x ≤ logOffset n m ∧ logOffset n m ≤ x + 1 / R,
      primeWeight η n m) ≤ 2000 / R)
    (hbinr : ∀ x : ℝ, (∑ m ∈ S with x ≤ logOffset n m ∧ logOffset n m ≤ x + r,
      primeWeight η n m) ≤ 2000 * r) :
    let F (t : ℝ) := ∑ m ∈ S, primeWeight η n m * sin (t * logOffset n m) / (π * logOffset n m)
    alignmentEnergy (fun t ↦ F (t + (k : ℝ) * alignmentPeriod n) - (-1 : ℝ) ^ k * F t) a L ≤
      15360000000 / (R * r) := by
  intro F
  let b := primeWeight η n
  let u := logOffset n
  let v (m : ℕ) := ((k : ℝ) * alignmentPeriod n) * u m
  let d (m : ℕ) := (cos (v m) - (-1 : ℝ) ^ k) / (π * u m)
  let e (m : ℕ) := sin (v m) / (π * u m)
  let A (t : ℝ) := ∑ m ∈ S, b m * d m * sin (t * u m)
  let B (t : ℝ) := ∑ m ∈ S, b m * e m * cos (t * u m)
  have hb (i : ℕ) (_ : i ∈ S) := hη.weight_nonneg n i
  have hd (i : ℕ) (hi : i ∈ S) :
      |d i| ≤ 2 * (1 / r ^ 2) * |u i| ∧ |d i| ≤ 2 / |u i| := by
    rw [← hkr]
    exact half_integer_coeff_bounds (hp i hi) (hz i hi) k _ (Set.mem_insert _ _)
  have he (i : ℕ) (hi : i ∈ S) :
      |e i| ≤ 2 * (1 / r ^ 2) * |u i| ∧ |e i| ≤ 2 / |u i| := by
    rw [← hkr]
    exact half_integer_coeff_bounds (hp i hi) (hz i hi) k _
      (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hB : Continuous B := by dsimp [B]; fun_prop
  have ha : a ≤ a + L := by linarith
  have hL : 0 < L := by linarith
  have hmul : 0 ≤ L * (40 * 2000 / R) := by
    exact mul_nonneg hL.le (div_nonneg (by norm_num) (by linarith))
  have hEA : (∫ t in a..a + L, A t ^ 2) ≤ L * (40 * 2000 / R) * (24 * 2000 / r) := by
    have h := tent_trig_energy S b u d hb hR (by norm_num) hbin a L hRL
    refine (le_trans ?_ h).trans (mul_le_mul_of_nonneg_left
      (coefficient_mass S b u d hb hr (by norm_num) hbinr
        (fun i hi ↦ (hd i hi).1) (fun i hi ↦ (hd i hi).2)) hmul)
    apply integral_mono_on ha ((hA.pow 2).intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    exact fun t _ ↦ le_add_of_nonneg_left (sq_nonneg _)
  have hEB : (∫ t in a..a + L, B t ^ 2) ≤ L * (40 * 2000 / R) * (24 * 2000 / r) := by
    have h := tent_trig_energy S b u e hb hR (by norm_num) hbin a L hRL
    refine (le_trans ?_ h).trans (mul_le_mul_of_nonneg_left
      (coefficient_mass S b u e hb hr (by norm_num) hbinr
        (fun i hi ↦ (he i hi).1) (fun i hi ↦ (he i hi).2)) hmul)
    apply integral_mono_on ha ((hB.pow 2).intervalIntegrable _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    exact fun t _ ↦ le_add_of_nonneg_right (sq_nonneg _)
  have hsplit (t : ℝ) : F (t + (k : ℝ) * alignmentPeriod n) - (-1 : ℝ) ^ k * F t =
      A t + B t := by
    dsimp only [F, A, B]
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    change b i * sin ((t + (k : ℝ) * alignmentPeriod n) * u i) / (π * u i) -
      (-1 : ℝ) ^ k * (b i * sin (t * u i) / (π * u i)) =
      b i * d i * sin (t * u i) + b i * e i * cos (t * u i)
    rw [add_mul, sin_add]
    dsimp only [d, e, v]
    ring
  unfold alignmentEnergy
  simp_rw [hsplit]
  calc
    _ ≤ (∫ t in a..a + L, 2 * A t ^ 2 + 2 * B t ^ 2) / L := by
      apply div_le_div_of_nonneg_right _ hL.le
      apply integral_mono_on ha (((hA.add hB).pow 2).intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro t _
      change (A t + B t) ^ 2 ≤ _
      nlinarith only [sq_nonneg (A t - B t)]
    _ ≤ (4 * (L * (40 * 2000 / R) * (24 * 2000 / r))) / L := by
      have hAi : IntervalIntegrable (fun t ↦ 2 * A t ^ 2) volume a (a + L) :=
        ((hA.pow 2).const_mul 2).intervalIntegrable _ _
      have hBi : IntervalIntegrable (fun t ↦ 2 * B t ^ 2) volume a (a + L) :=
        ((hB.pow 2).const_mul 2).intervalIntegrable _ _
      rw [integral_add hAi hBi, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      apply div_le_div_of_nonneg_right _ hL.le
      linarith only [hEA, hEB]
    _ = _ := by field_simp; ring

private theorem scaled_mean_alternation {n : ℕ} {η : ℝ → ℝ}
    (hη : BumpBounds η) (S : Finset ℕ) (hp : ∀ m ∈ S, 1 ≤ m)
    (hz : ∀ m ∈ S, |log (m : ℝ) - log (squareCenter n)| ≤ 1)
    (k : ℕ) (a L r : ℝ) (hL : 0 < L) (hr : 0 < r)
    (hkr : (k : ℝ) = 1 / r ^ 2)
    (hbinr : ∀ x : ℝ, (∑ m ∈ S with x ≤ logOffset n m ∧ logOffset n m ≤ x + r,
      primeWeight η n m) ≤ 2000 * r) :
    let F (t : ℝ) := ∑ m ∈ S, primeWeight η n m * sin (t * logOffset n m) / (π * logOffset n m)
    |alignmentMean (fun t ↦ F (t + (k : ℝ) * alignmentPeriod n) - (-1 : ℝ) ^ k * F t) a L| ≤
      48000 / (L * r) := by
  intro F
  let b := primeWeight η n
  let u := logOffset n
  let K (m : ℕ) := min (4 * (k : ℝ)) (4 / (π * u m ^ 2))
  have hb (i : ℕ) (_ : i ∈ S) := hη.weight_nonneg n i
  have hx : ((n * (n + 1) : ℕ) : ℝ) + 1 / 2 ≤ height n ^ 2 := by
    rw [← center_half_integer]
    exact center_le_height_sq n
  have hz' (m : ℕ) (hm : m ∈ S) :
      |log ((m : ℝ) / (((n * (n + 1) : ℕ) : ℝ) + 1 / 2))| ≤ 1 := by
    rw [← center_half_integer, log_div (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hp m hm)))
      (center_pos n).ne']
    exact hz m hm
  have hpre := OrbitResonance.abs_half_integer_window_shift_sub_le
      (n * (n + 1)) k (height n) (height_pos n) hx S b hp hz' hb a L hL
  dsimp only at hpre
  rw [← center_half_integer] at hpre
  have hpre' : |alignmentMean (fun t ↦ F (t + (k : ℝ) * alignmentPeriod n) -
      (-1 : ℝ) ^ k * F t) a L| ≤ (∑ m ∈ S, b m * K m) / L := by
    -- Restrict the offset identity to positive indices in the sums.
    have heq (t : ℝ) : (∑ m ∈ S, b m * sin (t * (height n * log ((m : ℝ) /
        squareCenter n))) / (π * (height n * log ((m : ℝ) / squareCenter n)))) = F t := by
      apply sum_congr rfl
      intro m hm
      rw [← offset_eq_log_div (hp m hm)]
    simp_rw [heq] at hpre
    refine hpre.trans_eq ?_
    congr 1
    apply sum_congr rfl
    intro m hm
    rw [← offset_eq_log_div (hp m hm)]
  refine hpre'.trans ?_
  have hM : (∑ m ∈ S, b m * K m) ≤ 48000 / r := by
    rw [← sum_filter_add_sum_filter_not S (fun m ↦ |u m| ≤ r)]
    have hI : (∑ m ∈ S with |u m| ≤ r, b m * K m) ≤ (2 * 2000 * r) * (4 * k) := by
      calc
        _ ≤ (∑ m ∈ S with |u m| ≤ r, b m) * (4 * k) := by
          rw [sum_mul]
          exact sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (min_le_left _ _)
            (hb m (mem_filter.mp hm).1)
        _ ≤ _ := mul_le_mul_of_nonneg_right (central_mass S b u hb hbinr) (by positivity)
    have hE : (∑ m ∈ S with ¬|u m| ≤ r, b m * K m) ≤ 4 * (4 * 2000 / r) := by
      simp only [not_le]
      calc
        _ ≤ 4 * ∑ m ∈ S with r < |u m|, b m / u m ^ 2 := by
          rw [mul_sum]
          apply sum_le_sum
          intro m hm
          have hle : K m ≤ 4 / u m ^ 2 := by
            refine (min_le_right _ _).trans ?_
            rw [mul_comm π, ← div_div]
            exact div_le_self (by positivity) (by linarith [pi_gt_three])
          exact (mul_le_mul_of_nonneg_left hle (hb m (mem_filter.mp hm).1)).trans_eq (by ring)
        _ ≤ _ := mul_le_mul_of_nonneg_left (tail_inverse_square S b u hb hr
          (by norm_num) hbinr) (by norm_num)
    refine (add_le_add hI hE).trans_eq ?_
    rw [hkr]
    field_simp
    ring
  exact (div_le_div_of_nonneg_right hM hL.le).trans_eq (by rw [div_div, mul_comm r L])

/-- Both signed differences are small for every translate in the half-integer orbit
with (1 ≤ k ≤ R²). The moment bounds are uniform in the starting time. -/
theorem eventually_prime_alignment_alternation :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ → ℝ, BumpBounds η → ∀ (a L R : ℝ) (k : ℕ),
      1 ≤ R → R ^ 2 ≤ n → R ≤ L → 1 ≤ k → (k : ℝ) ≤ R ^ 2 →
      let F (t : ℝ) := primeSignal η n (t + (k : ℝ) * alignmentPeriod n) -
        (-1 : ℝ) ^ k * primeSignal η n t
      alignmentEnergy F a L ≤ 15360000000 * sqrt k / R ∧
        |alignmentMean F a L| ≤ 48000 * sqrt k / L := by
  filter_upwards [eventually_frequency_mass] with n hfreq
  intro η hη a L R k hR hn hRL hk hkR F
  let S := alignmentTerms n
  have hp (m : ℕ) (hm : m ∈ S) := (mem_Icc.mp (mem_filter.mp hm).1).1
  have hz (m : ℕ) (hm : m ∈ S) := (mem_filter.mp hm).2
  have hb := hfreq η hη.le_one hη.support S hp
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hsqk : 0 < sqrt k := sqrt_pos.2 (by linarith)
  have hsquare : (sqrt (k : ℝ)) ^ 2 = k := sq_sqrt (by positivity)
  let r : ℝ := 1 / sqrt k
  have hr : 0 < r := one_div_pos.mpr hsqk
  have hru : r ≤ 1 := (div_le_iff₀ hsqk).2
    (by simpa only [one_mul, sqrt_one] using sqrt_le_sqrt hk')
  have hkr : (k : ℝ) = 1 / r ^ 2 := by
    rw [show r ^ 2 = 1 / (sqrt (k : ℝ)) ^ 2 by simp [r], one_div_div, div_one, hsquare]
  have hrn : (1 / r) ^ 2 ≤ n := by
    simpa only [r, one_div_div, div_one, hsquare] using hkR.trans hn
  have hbinr := bounds_at_radius S hb hr hru hrn
  have henergy := scaled_alternation hη S hp hz k a L R r hR hRL hr hkr (hb R hR hn) hbinr
  have hmean := scaled_mean_alternation hη S hp hz k a L r (by linarith) hr hkr hbinr
  have hrewrite : F = fun t ↦
      (∑ m ∈ S, primeWeight η n m * sin ((t + (k : ℝ) * alignmentPeriod n) * logOffset n m) /
        (π * logOffset n m)) -
      (-1 : ℝ) ^ k * (∑ m ∈ S,
        primeWeight η n m * sin (t * logOffset n m) / (π * logOffset n m)) := by
    funext t
    unfold F
    rw [primeSignal_eq_supported_sum hη, primeSignal_eq_supported_sum hη]
  rw [hrewrite]
  constructor
  · refine henergy.trans_eq ?_
    change 15360000000 / (R * (1 / sqrt (k : ℝ))) = _
    rw [mul_one_div, div_div_eq_mul_div]
  · refine hmean.trans_eq ?_
    change 48000 / (L * (1 / sqrt (k : ℝ))) = _
    rw [mul_one_div, div_div_eq_mul_div]

/-- Every truncation beyond frequency `r` has a uniform mean and mean-square
bound. The set `S` can be any subset of the arithmetic terms. -/
theorem eventually_alignment_truncation :
    ∀ᶠ n : ℕ in atTop, ∀ η : ℝ → ℝ, BumpBounds η → ∀ S ⊆ primeTerms n,
      ∀ (a L R r : ℝ), 1 ≤ R → R ^ 2 ≤ n → R ≤ L → 1 / R ≤ r → r ≤ 1 →
      let F (t : ℝ) := ∑ m ∈ S with r < |logOffset n m|,
        primeWeight η n m * sin (t * logOffset n m) / (π * logOffset n m)
      alignmentEnergy F a L ≤ 640000000 / (R * r) ∧
        |alignmentMean F a L| ≤ 16000 / (L * r) := by
  filter_upwards [eventually_frequency_mass] with n hfreq
  intro η hη S hS a L R r hR hRn hRL hRr hr₁ F
  let E := S.filter fun m ↦ r < |logOffset n m|
  let b := primeWeight η n
  let u := logOffset n
  have hR₀ : 0 < R := by linarith
  have hL : 0 < L := hR₀.trans_le hRL
  have hr : 0 < r := (one_div_pos.mpr hR₀).trans_le hRr
  have hrn : (1 / r) ^ 2 ≤ n := by
    have hinv := one_div_le_one_div_of_le (one_div_pos.mpr hR₀) hRr
    rw [one_div_div, div_one] at hinv
    exact (pow_le_pow_left₀ (by positivity : 0 ≤ 1 / r) hinv 2).trans hRn
  have hf := hfreq η hη.le_one hη.support S
    (fun _ hm ↦ (mem_Icc.mp (hS hm)).1)
  have hfE := hfreq η hη.le_one hη.support E
    (fun _ hm ↦ (mem_Icc.mp (hS (mem_filter.mp hm).1)).1)
  have hb (m : ℕ) (_ : m ∈ S) := hη.weight_nonneg n m
  have hbE (m : ℕ) (_ : m ∈ E) := hη.weight_nonneg n m
  have hex := tail_inverse_square S b u hb hr (by norm_num) (bounds_at_radius S hf hr hr₁ hrn)
  have hπ : (1 : ℝ) ≤ π := by linarith [pi_gt_three]
  have hπ₂ : (1 : ℝ) ≤ π ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hπ 2
  constructor
  · let G (t : ℝ) := ∑ m ∈ E, b m * sin (t * u m) / u m
    have heq (t : ℝ) : F t = G t / π := by
      dsimp only [F, G, E, b, u]
      rw [sum_div]
      exact sum_congr rfl fun _ _ ↦ by ring
    have henergy := sine_window_second_moment_le_of_tent_rows E b u a L (40 * 2000 / R) hL
      hbE (tent_rows_of_bins E b u hbE hR (by norm_num) (hfE R hR hRn) a L hRL)
    unfold alignmentEnergy
    simp_rw [heq, div_pow, intervalIntegral.integral_div]
    have hnonneg : 0 ≤ (∫ t in a..a + L, G t ^ 2) :=
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ ↦ sq_nonneg _)
    calc
      _ ≤ (∫ t in a..a + L, G t ^ 2) / L :=
        div_le_div_of_nonneg_right (div_le_self hnonneg hπ₂) hL.le
      _ ≤ (L * (40 * 2000 / R) * (4 * 2000 / r)) / L :=
        div_le_div_of_nonneg_right (henergy.trans
          (mul_le_mul_of_nonneg_left hex (by positivity))) hL.le
      _ = _ := by field_simp; ring
  · have hbound (m : ℕ) (hm : m ∈ E) :
        |∫ t in a..a + L, b m * sin (t * u m) / (π * u m)| ≤ 2 * (b m / u m ^ 2) := by
      have hu : u m ≠ 0 := by
        intro h
        have hm' : r < |u m| := (mem_filter.mp hm).2
        rw [h, abs_zero] at hm'
        exact hr.not_gt hm'
      have hInt : (∫ t in a..a + L, b m * sin (t * u m) / (π * u m)) =
          b m * (cos (a * u m) - cos ((a + L) * u m)) / (π * u m ^ 2) := by
        rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
          integral_comp_mul_right sin hu, integral_sin, smul_eq_mul]
        field_simp
      rw [hInt, abs_div, abs_mul, abs_of_nonneg (hbE m hm), abs_of_nonneg (by positivity :
        0 ≤ π * u m ^ 2)]
      have hcos : |cos (a * u m) - cos ((a + L) * u m)| ≤ 2 :=
        (abs_sub _ _).trans (by linarith [abs_cos_le_one (a * u m), abs_cos_le_one ((a + L) * u m)])
      calc
        _ ≤ b m * 2 / (π * u m ^ 2) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcos (hbE m hm)) (by positivity)
        _ ≤ b m * 2 / (u m ^ 2) :=
          div_le_div_of_nonneg_left (mul_nonneg (hbE m hm) (by norm_num)) (sq_pos_of_ne_zero hu)
            (le_mul_of_one_le_left (sq_nonneg _) hπ)
        _ = _ := by ring
    unfold alignmentMean
    rw [abs_div, abs_of_pos hL, intervalIntegral.integral_finsetSum (s := E)]
    · calc
        _ ≤ (∑ m ∈ E, 2 * (b m / u m ^ 2)) / L :=
          div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
            (sum_le_sum hbound)) hL.le
        _ ≤ (2 * (4 * 2000 / r)) / L := by
          rw [← mul_sum]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hex (by norm_num)) hL.le
        _ = _ := by field_simp; ring
    · intro m _
      have hc : Continuous (fun t ↦ b m * sin (t * u m) / (π * u m)) := by fun_prop
      exact hc.intervalIntegrable _ _

private theorem energy_transfer {f g : ℝ → ℝ} {a L δ : ℝ} (hL : 0 < L)
    (hg : Continuous g)
    (hm : AEStronglyMeasurable (fun t ↦ f t ^ 2) (volume.restrict (Set.Ioc a (a + L))))
    (hd : ∀ t ∈ Set.Icc a (a + L), |f t - g t| ≤ δ) :
    alignmentEnergy f a L ≤ 2 * alignmentEnergy g a L + 2 * δ ^ 2 := by
  have ha : a ≤ a + L := by linarith
  have hmaj (t : ℝ) (ht : t ∈ Set.Icc a (a + L)) : f t ^ 2 ≤ 2 * g t ^ 2 + 2 * δ ^ 2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hd t ht) 2
    rw [sq_abs] at hsq
    nlinarith only [hsq, sq_nonneg ((f t - g t) - g t)]
  have hcont : Continuous (fun t ↦ 2 * g t ^ 2 + 2 * δ ^ 2) :=
    ((hg.pow 2).const_mul 2).add continuous_const
  have hi : IntervalIntegrable (fun t ↦ f t ^ 2) volume a (a + L) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
    refine ((hcont.intervalIntegrable a (a + L)).1).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hmaj t (Set.Ioc_subset_Icc_self ht)
  unfold alignmentEnergy
  calc
    _ ≤ (∫ t in a..a + L, 2 * g t ^ 2 + 2 * δ ^ 2) / L :=
      div_le_div_of_nonneg_right
        (integral_mono_on ha hi (hcont.intervalIntegrable _ _) hmaj) hL.le
    _ = _ := by
      have hgi : IntervalIntegrable (fun t ↦ 2 * g t ^ 2) volume a (a + L) :=
        ((hg.pow 2).const_mul 2).intervalIntegrable _ _
      rw [integral_add hgi (continuous_const.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      field_simp
      ring

private theorem mean_transfer {f g : ℝ → ℝ} {a L δ : ℝ} (hL : 0 < L)
    (hg : Continuous g) (hm : AEStronglyMeasurable f (volume.restrict (Set.Ioc a (a + L))))
    (hd : ∀ t ∈ Set.Icc a (a + L), |f t - g t| ≤ δ) :
    |alignmentMean f a L| ≤ |alignmentMean g a L| + δ := by
  have ha : a ≤ a + L := by linarith
  have hgi := hg.intervalIntegrable (μ := volume) a (a + L)
  have hfi : IntervalIntegrable f volume a (a + L) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
    have hmajor : Continuous (fun t ↦ |g t| + δ) := hg.abs.add continuous_const
    refine ((hmajor.intervalIntegrable a (a + L)).1).mono' hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, ← sub_add_cancel (f t) (g t)]
    exact (abs_add_le _ _).trans (by linarith only [hd t (Set.Ioc_subset_Icc_self ht)])
  have hdiff : |(∫ t in a..a + L, f t) - ∫ t in a..a + L, g t| ≤ δ * L := by
    rw [← intervalIntegral.integral_sub hfi hgi, ← Real.norm_eq_abs]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := a) (b := a + L) (C := δ) (f := fun t ↦ f t - g t) (fun t ht ↦ by
        rw [Set.uIoc_of_le ha] at ht
        rw [Real.norm_eq_abs]
        exact hd t (Set.Ioc_subset_Icc_self ht))
    simpa only [add_sub_cancel_left, abs_of_pos hL] using h
  unfold alignmentMean
  rw [abs_div, abs_div, abs_of_pos hL]
  calc
    _ ≤ (|(∫ t in a..a + L, f t) - ∫ t in a..a + L, g t| +
      |∫ t in a..a + L, g t|) / L := by
      apply div_le_div_of_nonneg_right _ hL.le
      have hadd := abs_add_le ((∫ t in a..a + L, f t) - ∫ t in a..a + L, g t)
        (∫ t in a..a + L, g t)
      simpa only [sub_add_cancel] using hadd
    _ ≤ (δ * L + |∫ t in a..a + L, g t|) / L :=
      div_le_div_of_nonneg_right (by linarith only [hdiff]) hL.le
    _ = _ := by field_simp; ring

/-- Uniform finite alternation for the full sharp zero sum under RH. The translated
right endpoint controls the logarithmic approximation error. -/
theorem eventually_alignment_bounds (rh : RiemannHypothesis) {η : ℝ → ℝ} (hη : SmoothBump η) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ (a L R : ℝ) (k : ℕ),
      1 / 2 ≤ a → 1 ≤ R → R ^ 2 ≤ n → R ≤ L → 1 ≤ k → (k : ℝ) ≤ R ^ 2 →
      let b := a + L + (k : ℝ) * alignmentPeriod n
      let ε := K * log (b * height n + 10) / height n
      let F (t : ℝ) := alignmentSignal n (t + (k : ℝ) * alignmentPeriod n) -
        (-1 : ℝ) ^ k * alignmentSignal n t
      alignmentEnergy F a L ≤ 30720000000 * sqrt k / R + 8 * ε ^ 2 ∧
        |alignmentMean F a L| ≤ 48000 * sqrt k / L + 2 * ε := by
  obtain ⟨K, hK, hk⟩ := alignment_sharp_error rh hη
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_prime_alignment_alternation, eventually_ge_atTop (4 : ℕ)]
    with n halign hn
  intro a L R k ha hR hnR hRL hk₀ hkR b ε F
  let P := (k : ℝ) * alignmentPeriod n
  let f (t : ℝ) := alignmentSignal n (t + P) - (-1 : ℝ) ^ k * alignmentSignal n t
  let g (t : ℝ) := primeSignal η n (t + P) - (-1 : ℝ) ^ k * primeSignal η n t
  have hL : 0 < L := by linarith
  have hP : 0 ≤ P := mul_nonneg (Nat.cast_nonneg k) (alignmentPeriod_pos n).le
  have hε (t : ℝ) (ht₀ : 1 / 2 ≤ t) (ht₁ : t ≤ b) :
      |alignmentSignal n t - primeSignal η n t| ≤ ε := by
    refine (hk n hn t ht₀).trans ?_
    have h := mul_le_mul_of_nonneg_right ht₁ (height_pos n).le
    have hpos : 0 < t * height n + 10 :=
      add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (height_pos n).le) (by norm_num)
    have hlog := log_le_log hpos (show t * height n + 10 ≤ b * height n + 10 by linarith)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hK.le) (height_pos n).le
  have hd (t : ℝ) (ht : t ∈ Set.Icc a (a + L)) : |f t - g t| ≤ 2 * ε := by
    have ht₀ : 1 / 2 ≤ t := ha.trans ht.1
    have ht₁ : t ≤ b := ht.2.trans (le_add_of_nonneg_right hP)
    have ht₂ : t + P ≤ b := by
      change t + P ≤ a + L + P
      linarith [ht.2]
    have hd₀ := hε t ht₀ ht₁
    have hd₁ := hε (t + P) (ht₀.trans (le_add_of_nonneg_right hP)) ht₂
    change |alignmentSignal n (t + P) - (-1 : ℝ) ^ k * alignmentSignal n t -
      (primeSignal η n (t + P) - (-1 : ℝ) ^ k * primeSignal η n t)| ≤ _
    rw [show alignmentSignal n (t + P) - (-1 : ℝ) ^ k * alignmentSignal n t -
      (primeSignal η n (t + P) - (-1 : ℝ) ^ k * primeSignal η n t) =
      (alignmentSignal n (t + P) - primeSignal η n (t + P)) -
        (-1 : ℝ) ^ k * (alignmentSignal n t - primeSignal η n t) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_neg_one_pow, one_mul, two_mul]
    exact add_le_add hd₁ hd₀
  have hm (d : ℕ) :
      AEStronglyMeasurable (fun t ↦ f t ^ d) (volume.restrict (Set.Ioc a (a + L))) := by
    let F (t : ℝ) := 1 - 2 * zeroSignalThrough n b t
    have hF : Measurable F :=
      measurable_const.sub (measurable_const.mul (measurable_zeroSignalThrough n b))
    have hF' : Measurable (fun t ↦ F (t + P) - (-1 : ℝ) ^ k * F t) :=
      (hF.comp (measurable_id.add measurable_const)).sub (measurable_const.mul hF)
    refine (hF'.pow_const d).aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht₂ : t + P ≤ b := by
      change t + P ≤ a + L + P
      linarith [ht.2]
    have ht₁ : t ≤ b := ht.2.trans (le_add_of_nonneg_right hP)
    simp only [f, alignmentSignal_on ht₂, alignmentSignal_on ht₁, F]
  have hg : Continuous g := by
    have hp : Continuous (primeSignal η n) := by
      rw [show primeSignal η n = fun t ↦ ∑ m ∈ alignmentTerms n,
        primeWeight η n m * sin (t * logOffset n m) / (π * logOffset n m) from
          funext (primeSignal_eq_supported_sum hη.toBumpBounds n)]
      fun_prop
    exact (hp.comp (continuous_id.add continuous_const)).sub (hp.const_mul _)
  obtain ⟨hgE, hgM⟩ := halign η hη.toBumpBounds a L R k hR hnR hRL hk₀ hkR
  change alignmentEnergy g a L ≤ _ at hgE
  change |alignmentMean g a L| ≤ _ at hgM
  change alignmentEnergy f a L ≤ _ ∧ |alignmentMean f a L| ≤ _
  constructor
  · calc
      _ ≤ 2 * alignmentEnergy g a L + 2 * (2 * ε) ^ 2 := energy_transfer hL hg (hm 2) hd
      _ ≤ 2 * (15360000000 * sqrt (k : ℝ) / R) + 2 * (2 * ε) ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left hgE (by norm_num)) le_rfl
      _ = _ := by ring
  · exact (mean_transfer hL hg (by simpa only [pow_one] using hm 1) hd).trans
      (add_le_add hgM le_rfl)

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_prime_alignment_alternation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_prime_alignment_alternation

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_alignment_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_alignment_bounds

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_alignment_truncation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_alignment_truncation
