module

public import LegendreConjecture.CutoffNormalization
public import LegendreConjecture.PoleError
public import LegendreConjecture.TrivialZeroError
public import LegendreConjecture.ZeroSmoothing
public import LegendreConjecture.UniformWindows
import LegendreConjecture.SchwartzDensity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The error of passing from a smooth spectral sum to a sharp one. The
smooth formula itself is a separate assertion about the displayed terms. -/

@[expose] public section

noncomputable section

namespace LegendreConjecture.OneSidedZeros

open ExactCosineCriterion Filter MeasureTheory Real
open scoped ContDiff

/-- Smooth test profiles on the positive log-axis, translated to the origin. -/
structure SmoothBump (η : ℝ → ℝ) : Prop extends BumpBounds η where
  smooth : ContDiff ℝ ∞ η
  center : η 0 = 1
  even : η.Even

def poleProfile (η : ℝ → ℝ) (v : ℝ) := η v * exp (v / 2)

/-- The signed discrepancy of the smooth formula, including the pole,
trivial zeros, prime sum and all positive-imaginary zeros. -/
def smoothResidual (η : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  poleContribution (poleProfile η) n t - trivialContribution η n t -
    primeSignal η n t - 2 * (softC (cosineDensity η) n (t * height n) / height n)

def sharpResidual (η : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  1 - primeSignal η n t - 2 * (C n (t * height n) / height n)

theorem SmoothBump.soft_bound {η : ℝ → ℝ} (h : SmoothBump η) :
    ∃ A : ℝ, 0 < A ∧ ∀ (n : ℕ) (V : ℝ), 0 ≤ V →
      Summable (softTerm (cosineDensity η) n V) ∧
      |softC (cosineDensity η) n V - C n V| ≤ A * log (V + 10) := by
  obtain ⟨hφ,hone,hm⟩ := cosine_density_moments h.smooth h.support h.center
  exact softC_error hφ hone hm

private theorem SmoothBump.pole_bound {η : ℝ → ℝ} (h : SmoothBump η) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (t : ℝ), 0 ≤ t → ∀ w : ℝ, 0 ≤ w → w ≤ 1 → w ≤ 2 * t →
      w * |poleContribution (poleProfile η) n t - 1| ≤ K / height n := by
  have hd : ContDiff ℝ ∞ (poleProfile η) := h.smooth.mul (by fun_prop)
  have hs : ∀ v, 1 ≤ |v| → poleProfile η v = 0 := by
    intro v hv
    simp [poleProfile, h.support v hv]
  have h0 : poleProfile η 0 = 1 := by simp [poleProfile, h.center]
  obtain ⟨hφ,hone,hm⟩ := cosine_density_moments hd hs h0
  exact poleContribution_error hd.continuous hφ hone hm

/-- Uniform in the upper cutoff, including a cutoff at an ordinate. Take w = 1
above 1/2 or the one-sided weight down to t = 0. -/
theorem sharp_smooth_error {η : ℝ → ℝ} (h : SmoothBump η) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 4 ≤ n → ∀ t : ℝ, 0 ≤ t →
      ∀ w : ℝ, 0 ≤ w → w ≤ 1 → w ≤ 2 * t →
      w * |sharpResidual η n t - smoothResidual η n t| ≤
        K * log (t * height n + 10) / height n + 2 * t / (n : ℝ)^2 := by
  obtain ⟨A,hA,ha⟩ := h.soft_bound
  obtain ⟨B,hB,hb⟩ := h.pole_bound
  refine ⟨B + 2*A, by positivity, ?_⟩
  intro n hn t ht w hw hw1 hwt
  have hT : 0 < height n := by unfold height; positivity
  let V := t * height n
  have hV : 0 ≤ V := mul_nonneg ht hT.le
  let L := log (V + 10)
  have hL : 1 ≤ L := (le_log_iff_exp_le (by positivity : 0 < V + 10)).mpr
    (by linarith [exp_one_lt_three])
  let P := poleContribution (poleProfile η) n t
  let E := trivialContribution η n t
  let Z := softC (cosineDensity η) n V - C n V
  have he : |E| ≤ 2 * t / (n : ℝ)^2 := trivialContribution_bound
    (fun v ↦ by rw [abs_of_nonneg (h.nonneg v)]; exact h.le_one v) hn ht
  have hz : |Z| ≤ A * L := (ha n V hV).2
  have heq : sharpResidual η n t - smoothResidual η n t =
      -(P - 1) + (E + 2 * Z / height n) := by
    unfold sharpResidual smoothResidual
    dsimp only [V, Z, P, E]
    ring
  rw [heq]
  have hZ : |2 * Z / height n| ≤ 2 * (A * L) / height n := by
    rw [abs_div, abs_mul, abs_of_pos hT, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num)) hT.le
  calc
    _ ≤ w * (|-(P - 1)| + |E + 2 * Z / height n|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) hw
    _ ≤ B / height n + |E + 2 * Z / height n| := by
      rw [mul_add, abs_neg]
      exact add_le_add (hb n t ht w hw hw1 hwt) (mul_le_of_le_one_left (abs_nonneg _) hw1)
    _ ≤ B * L / height n + (2 * t / (n : ℝ)^2 + 2 * (A * L) / height n) :=
      add_le_add (div_le_div_of_nonneg_right (le_mul_of_one_le_right hB.le hL) hT.le)
        ((abs_add_le _ _).trans (add_le_add he hZ))
    _ = _ := by dsimp only [L,V]; ring

/-- One constant controls the entire fixed window, including its lower endpoint. -/
theorem window_sharp_smooth_error {η : ℝ → ℝ} (h : SmoothBump η) :
    ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ, 4 ≤ n → ∀ t ∈ Set.Icc (0 : ℝ) (2 * π),
      ∀ w : ℝ, 0 ≤ w → w ≤ 1 → w ≤ 2 * t →
      w * |sharpResidual η n t - smoothResidual η n t| ≤ K * log n / n := by
  obtain ⟨K,hK,hk⟩ := sharp_smooth_error h
  refine ⟨4 * K + 16, by positivity, fun n hn ↦ ?_⟩
  intro t ht w hw hw1 hwt
  obtain ⟨ht0,ht1⟩ := ht
  have hn4 : 4 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hT : (n : ℝ) ≤ height n := by unfold height; linarith
  have ht8 : t ≤ 8 := by linarith [pi_lt_four]
  have hl1 : 1 ≤ log n := (le_log_iff_exp_le hn0).mpr (by linarith [exp_one_lt_three])
  have hlarge : log (t * height n + 10) ≤ 4 * log n := by
    have hp : (n : ℝ) * 64 ≤ (n : ℝ)^4 := by
      have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hn4 3
      nlinarith [mul_le_mul_of_nonneg_left h3 hn0.le]
    have hnt := mul_le_mul_of_nonneg_right ht8 (hn0.le.trans hT)
    have hub : t * height n + 10 ≤ (n : ℝ) ^ 4 := by unfold height at *; linarith
    have hT0 := hn0.trans_le hT
    simpa only [log_pow, Nat.cast_ofNat] using log_le_log (by positivity) hub
  refine (hk n hn t ht0 w hw hw1 hwt).trans ?_
  calc
    _ ≤ K * (4 * log n) / n + (16 * log n) / n := by
      refine add_le_add ?_ ?_
      · exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlarge hK.le)
          (hn0.le.trans hT)).trans (div_le_div_of_nonneg_left (by positivity) hn0 hT)
      · exact (div_le_div_of_nonneg_right (by linarith : 2 * t ≤ 16 * log n)
          (sq_nonneg _)).trans (div_le_div_of_nonneg_left (by positivity) hn0 (by nlinarith))
    _ = _ := by ring

/-- Fixed-window form of the full error estimate. The smooth residual need
not vanish to obtain this bound on the difference of residuals. -/
theorem eventually_sharp_smooth_error {η : ℝ → ℝ} (h : SmoothBump η) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc (0 : ℝ) (2 * π),
      ∀ w : ℝ, 0 ≤ w → w ≤ 1 → w ≤ 2 * t →
      w * |sharpResidual η n t - smoothResidual η n t| ≤ ε := by
  obtain ⟨K,hK,hk⟩ := window_sharp_smooth_error h
  have hlog := (isLittleO_log_rpow_atTop (show 0 < (1 : ℝ) by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop)
  filter_upwards [eventually_ge_atTop (4 : ℕ),
    hlog.def (show 0 < ε / K by positivity)] with n hn hl
  intro t ht w hw hw1 hwt
  apply (hk n hn t ht w hw hw1 hwt).trans
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  simp only [Function.comp_apply, rpow_one, norm_eq_abs, abs_of_nonneg (log_natCast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hl
  field_simp at hl ⊢
  linarith

end LegendreConjecture.OneSidedZeros

/-- info: 'LegendreConjecture.OneSidedZeros.sharp_smooth_error' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.OneSidedZeros.sharp_smooth_error
