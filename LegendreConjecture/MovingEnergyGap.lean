module

public import LegendreConjecture.LongWindowCriterion
public import LegendreConjecture.MovingEnergyControl
import all LegendreConjecture.OneSidedZeros
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Moving-window energy bounds and a criterion using a signed zero sum. -/

public section

namespace LegendreConjecture.OneSidedZeros

open Filter MeasureTheory Real intervalIntegral

private theorem zeroSignalThrough_memLp (n : ℕ) (a b : ℝ) :
    MemLp (zeroSignalThrough n b) 2 (volume.restrict (Set.Ioc a b)) := by
  unfold zeroSignalThrough
  apply memLp_finsetSum
  intro z _
  exact (memLp_const _).indicator (measurable_cutoff n z).nullMeasurableSet

private theorem primeSignal_memLp (η : ℝ → ℝ) (n : ℕ) (a b : ℝ) :
    MemLp (primeSignal η n) 2 (volume.restrict (Set.Ioc a b)) :=
  (memLp_two_iff_integrable_sq (continuous_primeSignal η n).aestronglyMeasurable).2
    (((continuous_primeSignal η n).pow 2).intervalIntegrable a b).1

private theorem remainder_memLp (n : ℕ) (a b : ℝ) :
    MemLp (fun t ↦ 1 - 2 * zeroSignalThrough n b t) 2 (volume.restrict (Set.Ioc a b)) :=
  (memLp_const (1 : ℝ)).sub ((zeroSignalThrough_memLp n a b).const_mul 2)

private theorem moving_residual_le {η : ℝ → ℝ} {n : ℕ} {a L E : ℝ}
    (hL : 0 ≤ L) (hE : 0 ≤ E) (herr : ∀ t ∈ Set.Icc a (a + L),
      |1 - primeSignal η n t - 2 * zeroSignalThrough n (a + L) t| ≤ E) :
    residualEnergy η n a L ≤ E ^ 2 * L := by
  have hab := le_add_of_nonneg_right (a := a) hL
  let R (t : ℝ) := 1 - primeSignal η n t - 2 * zeroSignalThrough n (a + L) t
  have hR : MemLp R 2 (volume.restrict (Set.Ioc a (a + L))) :=
    ((memLp_const (1 : ℝ)).sub (primeSignal_memLp η n a (a + L))).sub
      ((zeroSignalThrough_memLp n a (a + L)).const_mul 2)
  have hInt : IntervalIntegrable (fun t ↦ (max 0 (R t)) ^ 2) volume a (a + L) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 <|
      by simpa only [IntegrableOn, max_comm (0 : ℝ)] using hR.pos_part.integrable_sq
  unfold residualEnergy
  calc
    _ ≤ ∫ _ : ℝ in a..a + L, E ^ 2 := by
      apply integral_mono_on hab hInt (continuous_const.intervalIntegrable _ _)
      intro t ht
      exact pow_le_pow_left₀ (le_max_left _ _)
        (max_le hE ((le_abs_self (R t)).trans (herr t ht))) 2
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm]

/-- For a smooth bump under RH, the residual is bounded by the logarithm of the
last cutoff divided by the normalization height, squared and multiplied by length. -/
theorem residualEnergy_moving_le_of_rh (rh : RiemannHypothesis) {η : ℝ → ℝ}
    (hη : SmoothBump η) : ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ), 4 ≤ n →
      ∀ a L : ℝ, 1 / 2 ≤ a → 0 ≤ L → residualEnergy η n a L ≤
        (A * log ((a + L) * height n + 10) / height n) ^ 2 * L := by
  obtain ⟨A, hA, hsharp⟩ := sharpResidual_moving_bound_of_rh rh hη
  refine ⟨A, hA, ?_⟩
  intro n hn a L ha hL
  have hT : 0 < height n := by unfold height; positivity
  have hN : 1 ≤ (a + L) * height n + 10 := by
    have h := mul_nonneg (show 0 ≤ a + L by linarith only [ha, hL]) hT.le
    linarith only [h]
  refine moving_residual_le hL (by positivity [log_nonneg hN]) ?_
  intro t ht
  have ht' := ha.trans ht.1
  have ht0 : 0 ≤ t := by linarith only [ht']
  rw [zeroSignalThrough_eq_raw n ht.2, ← sharpResidual]
  apply (hsharp n hn t ht').trans
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (log_le_log (by positivity : 0 < t * height n + 10)
      (add_le_add (mul_le_mul_of_nonneg_right ht.2 hT.le) le_rfl)) hA.le) hT.le

/-- The two-sided empty-anchor estimate with the integer abc distance parameter.
The three terms respectively come from the interior powers, exterior frequencies,
and the sharp formula. -/
theorem moving_empty_energy_le_of_rh (rh : RiemannHypothesis) {K : ℕ}
    (habc : AbcNineEighths K) {η : ℝ → ℝ} (hη : SmoothBump η) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, emptyInterval n → ∀ (D : ℕ),
      0 < D → K * 2 ^ 9 * 3 ^ 9 * D ^ 9 ≤ 2 * n → ∀ a L R : ℝ,
      1 / 2 ≤ a → 1 ≤ R → R ≤ L → R ^ 2 ≤ n →
      (∫ t in a..a + L, (1 - 2 * zeroSignalThrough n (a + L) t) ^ 2) ≤
        (3 * (4 * squarePrimePowerBudget n / (D : ℝ)) ^ 2 + 1920000000 / R +
          3 * (A * log ((a + L) * height n + 10) / height n) ^ 2) * L := by
  obtain ⟨A, hA, hsharp⟩ := sharpResidual_moving_bound_of_rh rh hη
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_window_estimates, eventually_ge_atTop (4 : ℕ)] with n hw hn
  intro he D hD hscale a L R ha hR hRL hRn
  have hL : 0 ≤ L := by linarith only [hR, hRL]
  have hab := le_add_of_nonneg_right (a := a) hL
  have hT : 0 < height n := by unfold height; positivity
  let E := A * log ((a + L) * height n + 10) / height n
  let U := 4 * squarePrimePowerBudget n / (D : ℝ)
  let I (t : ℝ) := ∑ m ∈ (primeTerms n).filter (fun m ↦ |logOffset n m| ≤ 1),
    primeWeight η n m * kernel (logOffset n m) t
  let F (t : ℝ) := ∑ m ∈ exteriorPrimeTerms n,
    primeWeight η n m * sin (t * logOffset n m) / logOffset n m
  have hF : Continuous F := by dsimp only [F]; fun_prop
  have hI (t : ℝ) : |I t| ≤ U :=
    abs_interior_prime_signal_le_of_abc habc (by omega) hD hscale hη.nonneg hη.le_one he t
  have hconst : IntervalIntegrable (fun _ : ℝ ↦ 3 * U ^ 2 + 3 * E ^ 2) volume a (a + L) :=
    continuous_const.intervalIntegrable _ _
  have hpoly : IntervalIntegrable (fun t ↦ 3 * F t ^ 2) volume a (a + L) :=
    ((hF.pow 2).const_mul _).intervalIntegrable _ _
  have hrem : IntervalIntegrable (fun t ↦ (1 - 2 * zeroSignalThrough n (a + L) t) ^ 2)
      volume a (a + L) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
        (remainder_memLp n a (a + L)).integrable_sq
  have hbound (t : ℝ) (ht : t ∈ Set.Icc a (a + L)) :
      (1 - 2 * zeroSignalThrough n (a + L) t) ^ 2 ≤ 3 * U ^ 2 + 3 * E ^ 2 + 3 * F t ^ 2 := by
    let S := sharpResidual η n t
    have ht' := ha.trans ht.1
    have hs : |S| ≤ E := by
      apply (hsharp n hn t ht').trans
      dsimp only [E]
      have ht0 : 0 ≤ t := by linarith only [ht']
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (log_le_log (by positivity : 0 < t * height n + 10)
          (add_le_add (mul_le_mul_of_nonneg_right ht.2 hT.le) le_rfl)) hA.le) hT.le
    have heq : 1 - 2 * zeroSignalThrough n (a + L) t = I t + F t / π + S := by
      rw [zeroSignalThrough_eq_raw n ht.2]
      unfold S sharpResidual
      rw [primeSignal_split]
      dsimp only [I, F]
      ring
    have hF' : |F t / π| ≤ |F t| := by
      rw [abs_div, abs_of_pos pi_pos]
      exact div_le_self (abs_nonneg _) (by linarith only [pi_gt_three])
    have hu := pow_le_pow_left₀ (abs_nonneg _) (hI t) 2
    have he' := pow_le_pow_left₀ (abs_nonneg _) hs 2
    have hf' := pow_le_pow_left₀ (abs_nonneg _) hF' 2
    rw [sq_abs] at hu he'
    rw [sq_abs, sq_abs] at hf'
    rw [heq]
    nlinarith only [hu, he', hf', sq_nonneg (I t - F t / π), sq_nonneg (I t - S),
      sq_nonneg (F t / π - S)]
  have hE := (hw η hη.toBumpBounds).sine_energy hη.toBumpBounds a L R hR hRn hRL
  calc
    _ ≤ ∫ t in a..a + L, (3 * U ^ 2 + 3 * E ^ 2) + 3 * F t ^ 2 :=
      integral_mono_on hab hrem (hconst.add hpoly) hbound
    _ = L * (3 * U ^ 2 + 3 * E ^ 2) + 3 * (∫ t in a..a + L, F t ^ 2) := by
      rw [intervalIntegral.integral_add hconst hpoly, intervalIntegral.integral_const, smul_eq_mul,
        add_sub_cancel_left, intervalIntegral.integral_const_mul]
    _ ≤ _ := by
      dsimp only [E, U]
      calc
        _ ≤ L * (3 * (4 * squarePrimePowerBudget n / (D : ℝ)) ^ 2 +
              3 * (A * log ((a + L) * height n + 10) / height n) ^ 2) +
                3 * (L * (40 * 2000 / R) * (4 * 2000)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hE (by norm_num))
        _ = _ := by ring

private theorem squarePrimePowerBudget_le_log_sq {n : ℕ} (hn : 2 ≤ n) :
    squarePrimePowerBudget n ≤ (9 / log 2) * log (n : ℝ) ^ 2 := by
  let B := n ^ 2 + 2 * n
  let k := Nat.log 2 B
  let S := k.primesLE.erase 2
  have hB : 0 < B := by dsimp only [B]; positivity
  have hlogB := log_natCast_nonneg B
  have htwo : 0 < log 2 := log_pos (by norm_num)
  have hcard : S.card ≤ k := by
    have hsubset : S ⊆ Finset.Icc 1 k := by
      intro r hr
      obtain ⟨hle, hp⟩ := Nat.mem_primesLE.mp (Finset.mem_erase.mp hr).2
      exact Finset.mem_Icc.mpr ⟨hp.one_lt.le, hle⟩
    simpa using Finset.card_le_card hsubset
  have hk : (k : ℝ) ≤ log B / log 2 := by
    rw [le_div_iff₀ htwo, ← log_pow]
    apply log_le_log (by positivity)
    exact_mod_cast Nat.pow_log_le_self 2 hB.ne'
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hBpow : (B : ℝ) ≤ (n : ℝ) ^ 3 := by
    dsimp only [B]
    push_cast
    nlinarith only [mul_nonneg (sub_nonneg.mpr hnR) (Nat.cast_nonneg (α := ℝ) n),
      mul_nonneg (sub_nonneg.mpr hnR) (sq_nonneg (n : ℝ))]
  have hlog : log B ≤ 3 * log (n : ℝ) := by
    simpa [log_pow] using log_le_log (by exact_mod_cast hB) hBpow
  change (∑ r ∈ S, log B / (r : ℝ)) ≤ _
  calc
    _ ≤ ∑ _r ∈ S, log B := by
      apply Finset.sum_le_sum
      intro r hr
      have hp := (Nat.mem_primesLE.mp (Finset.mem_erase.mp hr).2).2
      exact div_le_self hlogB (by exact_mod_cast hp.one_lt.le)
    _ = (S.card : ℝ) * log B := by simp
    _ ≤ (log B / log 2) * log B :=
      mul_le_mul_of_nonneg_right ((by exact_mod_cast hcard : (S.card : ℝ) ≤ k).trans hk) hlogB
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      apply div_le_div_of_nonneg_right _ htwo.le
      have hnlog : 0 ≤ 3 * log (n : ℝ) := by positivity [log_natCast_nonneg n]
      nlinarith only [mul_le_mul hlog hlog hlogB hnlog]

private theorem eventually_abc_distance_ninth_root (K : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ D : ℕ, 0 < D ∧
      K * 2 ^ 9 * 3 ^ 9 * D ^ 9 ≤ 2 * n ∧ (n : ℝ) ^ (1 / 9 : ℝ) ≤ 2 * c * (D : ℝ) := by
  let M := K * 2 ^ 9 * 3 ^ 9 + 1
  let c := (M : ℝ) ^ (1 / 9 : ℝ)
  have hM : 0 < (M : ℝ) := by dsimp only [M]; positivity
  have hc : 0 < c := rpow_pos_of_pos hM _
  have hpow {x : ℝ} (hx : 0 ≤ x) : (x ^ (1 / 9 : ℝ)) ^ (9 : ℕ) = x := by
    rw [← Real.rpow_mul_natCast hx]
    norm_num
  have hroot : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 / 9 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show 0 < (1 / 9 : ℝ) by norm_num)).comp tendsto_natCast_atTop_atTop
  refine ⟨c, hc, ?_⟩
  filter_upwards [hroot.eventually_ge_atTop c] with n hn
  let x := (n : ℝ) ^ (1 / 9 : ℝ) / c
  let D := ⌊x⌋₊
  have hx : 1 ≤ x := (le_div_iff₀ hc).2 (by simpa using hn)
  have hD : 1 ≤ D := Nat.le_floor (by simpa using hx)
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  refine ⟨D, by omega, ?_, ?_⟩
  · have hdc : (D : ℝ) * c ≤ (n : ℝ) ^ (1 / 9 : ℝ) :=
      (le_div_iff₀ hc).1 (Nat.floor_le (zero_le_one.trans hx))
    have hdn := pow_le_pow_left₀ (by positivity : 0 ≤ (D : ℝ) * c) hdc 9
    rw [mul_pow, hpow (Nat.cast_nonneg n), show c ^ (9 : ℕ) = M from hpow hM.le] at hdn
    have hn' : D ^ 9 * M ≤ n := by exact_mod_cast hdn
    calc
      K * 2 ^ 9 * 3 ^ 9 * D ^ 9 ≤ M * D ^ 9 :=
        Nat.mul_le_mul_right _ (by dsimp only [M]; omega)
      _ ≤ n := (mul_comm _ _).trans_le hn'
      _ ≤ 2 * n := by omega
  · have hxd : x ≤ 2 * (D : ℝ) := (Nat.lt_floor_add_one x).le.trans (by linarith only [hD'])
    have h := (div_le_iff₀ hc).1 hxd
    nlinarith only [h]

/-- The moving-window rate with `R = min(L, √n)` and the full ninth-root abc power. -/
theorem moving_empty_energy_rate_of_rh (rh : RiemannHypothesis) {K : ℕ}
    (habc : AbcNineEighths K) {η : ℝ → ℝ} (hη : SmoothBump η) :
    ∃ B A : ℝ, 0 < B ∧ 0 < A ∧ ∀ᶠ n : ℕ in atTop, emptyInterval n →
      ∀ a L : ℝ, 1 / 2 ≤ a → 1 ≤ L →
      (∫ t in a..a + L, (1 - 2 * zeroSignalThrough n (a + L) t) ^ 2) ≤
        (B * (log (n : ℝ) ^ 2 / (n : ℝ) ^ (1 / 9 : ℝ)) ^ 2 +
          1920000000 / min L (sqrt n) +
          3 * (A * log ((a + L) * height n + 10) / height n) ^ 2) * L := by
  obtain ⟨A, hA, he⟩ := moving_empty_energy_le_of_rh rh habc hη
  obtain ⟨c, hc, hd⟩ := eventually_abc_distance_ninth_root K
  have hlog : 0 < log 2 := log_pos (by norm_num)
  refine ⟨3 * (72 * c / log 2) ^ 2, A, by positivity, hA, ?_⟩
  filter_upwards [he, hd, eventually_ge_atTop (2 : ℕ)] with n hn hd' hn2
  obtain ⟨D, hD, hscale, hroot⟩ := hd'
  intro hempty a L ha hL
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) < n := by linarith only [hnR]
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hsqrt : 1 ≤ sqrt (n : ℝ) := le_sqrt_of_sq_le (by linarith only [hnR])
  have hRp : 1 ≤ min L (sqrt (n : ℝ)) := le_min hL hsqrt
  have hRs : (min L (sqrt (n : ℝ))) ^ 2 ≤ n :=
    (pow_le_pow_left₀ (zero_le_one.trans hRp) (min_le_right _ _) 2).trans_eq (sq_sqrt hn0.le)
  refine (hn hempty D hD hscale a L _ ha hRp (min_le_left _ _) hRs).trans ?_
  have hC : 0 ≤ squarePrimePowerBudget n := Finset.sum_nonneg fun _ _ ↦
    div_nonneg (log_natCast_nonneg _) (by positivity)
  have hbound : 4 * squarePrimePowerBudget n / (D : ℝ) ≤
      (72 * c / log 2) * (log (n : ℝ) ^ 2 / (n : ℝ) ^ (1 / 9 : ℝ)) := by
    have hp : 0 < (n : ℝ) ^ (1 / 9 : ℝ) := rpow_pos_of_pos hn0 _
    calc
      _ ≤ 4 * ((9 / log 2) * log (n : ℝ) ^ 2) / (D : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (squarePrimePowerBudget_le_log_sq hn2)
          (by norm_num)) hDR.le
      _ = (36 * (log (n : ℝ) ^ 2) / log 2) / (D : ℝ) := by ring
      _ = (36 * log (n : ℝ) ^ 2 / log 2) * (2 * c) / (2 * c * (D : ℝ)) := by
        field_simp [hc.ne', hDR.ne', hlog.ne']
      _ ≤ (36 * log (n : ℝ) ^ 2 / log 2) * (2 * c) / (n : ℝ) ^ (1 / 9 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hp hroot
      _ = _ := by ring
  have hsquare := (pow_le_pow_left₀ (show 0 ≤ 4 * squarePrimePowerBudget n / (D : ℝ) by
    positivity) hbound 2).trans_eq (mul_pow _ _ _)
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans hL)
  rw [mul_assoc]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsquare (by norm_num)) le_rfl) le_rfl

/-- A signed first-moment saving below one half gives a quadratic deficit lower bound. -/
theorem moving_deficit_ge_of_signed_mean {n : ℕ} {a L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (hmean : (∫ t in a..a + L, zeroSignalThrough n (a + L) t) ≤ (1 / 2 - ε) * L) :
    (2 * ε) ^ 2 * L ≤ deficitEnergy n a L := by
  have hab := le_add_of_nonneg_right (a := a) hL
  let F (t : ℝ) := 1 - 2 * zeroSignalThrough n (a + L) t
  have hFLp : MemLp F 2 (volume.restrict (Set.Ioc a (a + L))) :=
    remainder_memLp n a (a + L)
  have hF : IntervalIntegrable F volume a (a + L) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 (hFLp.integrable (by norm_num))
  have hZ : IntervalIntegrable (zeroSignalThrough n (a + L)) volume a (a + L) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      ((zeroSignalThrough_memLp n a (a + L)).integrable (by norm_num))
  have hInt : IntervalIntegrable (fun t ↦ (max 0 (F t)) ^ 2) volume a (a + L) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 <|
      by simpa only [IntegrableOn, max_comm (0 : ℝ)] using hFLp.pos_part.integrable_sq
  have hFmean : 2 * ε * L ≤ ∫ t in a..a + L, F t := by
    unfold F
    rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _) (hZ.const_mul 2),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul,
      add_sub_cancel_left, mul_one]
    nlinarith only [hmean]
  have hcompare : (∫ t in a..a + L, (4 * ε) * F t - (2 * ε) ^ 2) ≤ deficitEnergy n a L := by
    apply integral_mono_on hab ((hF.const_mul _).sub (continuous_const.intervalIntegrable _ _)) hInt
    intro t _
    have h := mul_le_mul_of_nonneg_left (le_max_right 0 (F t)) (by positivity : 0 ≤ 4 * ε)
    nlinarith only [h, sq_nonneg (max 0 (F t) - 2 * ε)]
  rw [intervalIntegral.integral_sub (hF.const_mul _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
    add_sub_cancel_left] at hcompare
  have hmult := mul_le_mul_of_nonneg_left hFmean (by positivity : 0 ≤ 4 * ε)
  nlinarith only [hcompare, hmult]

/-- The remaining input is a signed average of the normalized cosine sum.
The logarithmic endpoint/height ratio allows cutoffs much larger than polynomial height. -/
theorem eventually_legendre_of_moving_signed_mean (rh : RiemannHypothesis)
    {K : ℕ} (habc : AbcNineEighths K) {ε : ℝ} (hε : 0 < ε)
    (hmean : ∀ L₀ : ℝ, 1 ≤ L₀ → ∀ ρ : ℝ, 0 < ρ → ∀ᶠ n : ℕ in atTop,
      ∃ a L : ℝ, 1 / 2 ≤ a ∧ L₀ ≤ L ∧ log ((a + L) * height n + 10) / height n ≤ ρ ∧
        (∫ t in a..a + L, zeroSignalThrough n (a + L) t) ≤ (1 / 2 - ε) * L) :
    EventuallyLegendre := by
  obtain ⟨η, hη⟩ := exists_smoothBump
  obtain ⟨A, hA, hr⟩ := residualEnergy_moving_le_of_rh rh hη
  apply eventually_legendre_of_energy_gap habc (δ := 3 * ε ^ 2) (by positivity)
  intro L₀ hL₀
  filter_upwards [hmean L₀ hL₀ (ε / (2 * A)) (by positivity), eventually_ge_atTop (4 : ℕ)]
    with n hw hn
  obtain ⟨a, L, ha, hL, hlog, hmean'⟩ := hw
  have hLpos : 0 < L := zero_lt_one.trans_le (hL₀.trans hL)
  have hT : 0 < height n := by unfold height; positivity
  let V := (a + L) * height n + 10
  have hV : 1 ≤ V := by
    have h := mul_nonneg (show 0 ≤ a + L by linarith only [ha, hLpos]) hT.le
    dsimp only [V]
    linarith only [h]
  have hsmall : A * log V / height n ≤ ε / 2 := by
    rw [mul_div_assoc]
    refine (mul_le_mul_of_nonneg_left hlog hA.le).trans_eq ?_
    field_simp [hA.ne']
  have hres := (hr n hn a L ha hLpos.le).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity [log_nonneg hV]) hsmall 2) hLpos.le)
  have hdef := moving_deficit_ge_of_signed_mean hLpos.le hε.le hmean'
  refine ⟨η, hη.toBumpBounds, a, L, hL, ?_⟩
  nlinarith only [hres, hdef, mul_pos (sq_pos_of_pos hε) hLpos]

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.residualEnergy_moving_le_of_rh' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.residualEnergy_moving_le_of_rh

/-- info: 'LegendreConjecture.OneSidedZeros.moving_empty_energy_le_of_rh' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.moving_empty_energy_le_of_rh

/-- info: 'LegendreConjecture.OneSidedZeros.moving_empty_energy_rate_of_rh' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.moving_empty_energy_rate_of_rh

/-- info: 'LegendreConjecture.OneSidedZeros.eventually_legendre_of_moving_signed_mean' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.eventually_legendre_of_moving_signed_mean
