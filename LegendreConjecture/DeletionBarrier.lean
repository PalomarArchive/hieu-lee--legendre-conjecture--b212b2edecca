module

public import LegendreConjecture.ShortMoments
public import LegendreConjecture.IntervalUpperSieve
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stability of short-interval moments under dyadic deletion

An eventual linear bound on square-interval mass gives a square-root bound on
the total deleted weight. Only a square-root number of centers in a block can
see a deletion. This controls the change of short-interval moments and permits
the transfer of moment asymptotics above that scale.
-/

@[expose] public section

namespace LegendreConjecture

open Filter Finset Asymptotics
open scoped Asymptotics Topology

/-- An eventual linear bound for the weight in each open square interval. -/
def MassBound (a : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∑ m ∈ Ioo (n ^ 2) ((n + 1) ^ 2), a m ≤ C * n

/-- The short-interval upper sieve gives a linear mass bound for von Mangoldt weights. -/
theorem massBound_vonMangoldt : MassBound ArithmeticFunction.vonMangoldt 200 := by
  unfold MassBound
  obtain ⟨N, hN⟩ := eventually_atTop.mp eventually_mangoldt_Ioc_le
  filter_upwards [eventually_ge_atTop (max N 2)] with n hn
  have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
  have hleft : 2 * n ≤ n ^ 2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right n hn2
  have hright : n ^ 2 + 2 * n ≤ (2 * n) ^ 6 := by
    calc
      n ^ 2 + 2 * n ≤ (2 * n) ^ 2 := by
        rw [mul_pow]
        omega
      _ ≤ (2 * n) ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
  have heq : Ioo (n ^ 2) ((n + 1) ^ 2) = Ioc (n ^ 2) (n ^ 2 + 2 * n) := by
    ext m
    have hs : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    simp only [mem_Ioo, mem_Ioc, hs, Nat.lt_succ_iff]
  rw [heq]
  have hu := hN (2 * n) (by have := (le_max_left N 2).trans hn; omega) (n ^ 2) hleft hright
  push_cast at hu
  linarith only [hu]

/-- Deleting a nonnegative weight preserves its square-interval mass bound. -/
theorem massBound_deleteDyadic {a : ℕ → ℝ} {C : ℝ} (ha : 0 ≤ a) (h : MassBound a C) :
    MassBound (deleteDyadic a) C := by
  unfold MassBound at h ⊢
  filter_upwards [h] with n hn
  exact (sum_le_sum fun m _ ↦ deleteDyadic_le ha m).trans hn

private theorem massBound_uniform {a : ℕ → ℝ} {C : ℝ} (ha : 0 ≤ a) (h : MassBound a C) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, ∑ m ∈ Ioo (n ^ 2) ((n + 1) ^ 2), a m ≤ D * n := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  let B := ∑ m ∈ Iic ((N + 1) ^ 2), a m
  have hB : 0 ≤ B := sum_nonneg fun m _ ↦ ha m
  refine ⟨max C 0 + B, add_nonneg (le_max_right _ _) hB, fun n ↦ ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (mul_le_mul_of_nonneg_right
      (le_add_of_le_of_nonneg (le_max_left _ _) hB) (Nat.cast_nonneg n))
  by_cases hn0 : n = 0
  · subst n
    have he : Ioo (0 : ℕ) 1 = ∅ := eq_empty_iff_forall_notMem.mpr fun m hm ↦ by
      obtain ⟨hl, hu⟩ := mem_Ioo.mp hm
      omega
    simp [he]
  have hnR : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn0)
  have hs : (∑ m ∈ Ioo (n ^ 2) ((n + 1) ^ 2), a m) ≤ B := by
    apply sum_le_sum_of_subset_of_nonneg _ (fun m _ _ ↦ ha m)
    intro m hm
    exact mem_Iic.mpr ((mem_Ioo.mp hm).2.le.trans (Nat.pow_le_pow_left (by omega) 2))
  calc
    _ ≤ B := hs
    _ ≤ B * n := le_mul_of_one_le_right hB hnR
    _ ≤ (max C 0 + B) * n :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (le_max_right _ _)) (Nat.cast_nonneg n)

private def dyadicIndices (M : ℕ) : Finset ℕ :=
  range (Nat.log 2 M + 1)

private theorem mem_dyadicIndices {k M : ℕ} (h : 2 ^ k ≤ M) : k ∈ dyadicIndices M :=
  mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) h))

private theorem sum_dyadicIndices_le {M : ℕ} (hM : 0 < M) :
    (∑ k ∈ dyadicIndices M, (2 : ℕ) ^ k) ≤ 2 * M := by
  have hgeom := geom_sum_mul_add (1 : ℕ) (Nat.log 2 M + 1)
  norm_num only [mul_one, Nat.reduceAdd] at hgeom
  rw [pow_succ] at hgeom
  have hpow := Nat.pow_log_le_self 2 hM.ne'
  change ∑ k ∈ range (Nat.log 2 M + 1), (2 : ℕ) ^ k ≤ 2 * M
  omega

private noncomputable def deletedWeight (a : ℕ → ℝ) (m : ℕ) : ℝ :=
  a m - deleteDyadic a m

private theorem deletedWeight_nonneg {a : ℕ → ℝ} (ha : 0 ≤ a) (m : ℕ) :
    0 ≤ deletedWeight a m :=
  sub_nonneg.mpr (deleteDyadic_le ha m)

private theorem deletedWeight_eq_zero {a : ℕ → ℝ} {m : ℕ} (hm : ¬ InDyadicSquare m) :
    deletedWeight a m = 0 := by
  simp [deletedWeight, deleteDyadic_of_not hm]

private theorem sum_deletedWeight_le {a : ℕ → ℝ} {D : ℝ} (ha : 0 ≤ a) (hD : 0 ≤ D)
    (hmass : ∀ n : ℕ, ∑ m ∈ Ioo (n ^ 2) ((n + 1) ^ 2), a m ≤ D * n)
    {x : ℕ} (hx : 0 < x) :
    ∑ m ∈ Iic x, deletedWeight a m ≤ 2 * D * Real.sqrt x := by
  classical
  let s := dyadicIndices x.sqrt
  let I (k : ℕ) := Ioo ((2 ^ k : ℕ) ^ 2) ((2 ^ k + 1) ^ 2)
  have hcover : ∀ m ∈ Iic x, InDyadicSquare m → m ∈ s.biUnion I := by
    intro m hm ⟨k, hkm⟩
    have hle := hkm.1.le.trans (mem_Iic.mp hm)
    exact mem_biUnion.mpr ⟨k, mem_dyadicIndices (Nat.le_sqrt'.mpr hle),
      mem_Ioo.mpr hkm⟩
  have hdisj : (s : Set ℕ).PairwiseDisjoint I := by
    have hdisjoint {i j : ℕ} (hij : i < j) : Disjoint (I i) (I j) := by
      refine disjoint_left.mpr fun m hi hj ↦ ?_
      have hbase : (2 : ℕ) ^ i + 1 ≤ 2 ^ j :=
        Nat.succ_le_of_lt (Nat.pow_lt_pow_right (by decide) hij)
      exact (mem_Ioo.mp hi).2.not_ge
        ((Nat.pow_le_pow_left hbase 2).trans (mem_Ioo.mp hj).1.le)
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact hdisjoint hij
    · exact (hdisjoint hji).symm
  calc
    _ = ∑ m ∈ (Iic x).filter InDyadicSquare, deletedWeight a m := by
      symm
      apply sum_subset (filter_subset _ _)
      intro m hm hn
      exact deletedWeight_eq_zero (fun hd ↦ hn (mem_filter.mpr ⟨hm, hd⟩))
    _ ≤ ∑ m ∈ s.biUnion I, a m := by
      refine (sum_le_sum fun m _ ↦ sub_le_self _ (deleteDyadic_nonneg ha m)).trans
        (sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ ↦ ha m))
      intro m hm
      exact hcover m (mem_filter.mp hm).1 (mem_filter.mp hm).2
    _ = ∑ k ∈ s, ∑ m ∈ I k, a m := sum_biUnion hdisj
    _ ≤ ∑ k ∈ s, D * ((2 : ℕ) ^ k : ℕ) := sum_le_sum fun k _ ↦ hmass (2 ^ k)
    _ ≤ 2 * D * Real.sqrt x := by
      rw [← mul_sum]
      have hsum : (∑ k ∈ s, (((2 : ℕ) ^ k : ℕ) : ℝ)) ≤ 2 * (x.sqrt : ℝ) := by
        exact_mod_cast sum_dyadicIndices_le (Nat.sqrt_pos.mpr hx)
      calc
        _ ≤ D * (2 * (x.sqrt : ℝ)) := mul_le_mul_of_nonneg_left hsum hD
        _ = 2 * D * x.sqrt := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by positivity)

/-- The cumulative deleted weight is at most of square-root order. -/
theorem deletedMass_isBigO {a : ℕ → ℝ} {C : ℝ} (ha : 0 ≤ a) (h : MassBound a C) :
    (fun x : ℕ ↦ ∑ m ∈ Iic x, a m - ∑ m ∈ Iic x, deleteDyadic a m)
      =O[atTop] fun x : ℕ ↦ Real.sqrt x := by
  obtain ⟨D, hD, hmass⟩ := massBound_uniform ha h
  apply IsBigO.of_bound (2 * D)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with x hx
  rw [← sum_sub_distrib]
  change ‖∑ m ∈ Iic x, deletedWeight a m‖ ≤ _
  rw [Real.norm_of_nonneg (sum_nonneg fun m _ ↦ deletedWeight_nonneg ha m),
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact sum_deletedWeight_le ha hD hmass hx

/-- A global error bound that dominates the square-root scale is stable under deletion. -/
theorem globalError_deleteDyadic {a : ℕ → ℝ} {C : ℝ} (ha : 0 ≤ a) (h : MassBound a C)
    {g : ℕ → ℝ} (hg : (fun x : ℕ ↦ Real.sqrt x) =O[atTop] g)
    (herr : (fun x : ℕ ↦ ∑ m ∈ Iic x, a m - x) =O[atTop] g) :
    (fun x : ℕ ↦ ∑ m ∈ Iic x, deleteDyadic a m - x) =O[atTop] g :=
  (herr.sub ((deletedMass_isBigO ha h).trans hg)).congr_left fun _ ↦ by ring

private theorem shortDev_sub_deleteDyadic (a : ℕ → ℝ) (x H : ℕ) :
    shortDev a x H - shortDev (deleteDyadic a) x H =
      ∑ m ∈ Ioc x (x + H), deletedWeight a m := by
  simp only [shortDev, deletedWeight, sum_sub_distrib]
  ring

open scoped Classical in
private theorem deletionCenters_card_le {s : Finset ℕ} {X : ℕ} (hX : 0 < X)
    (hs : s ⊆ Ico X (4 * X)) :
    (s.filter fun x ↦ ∃ m ∈ Ioc x (x + X.sqrt), InDyadicSquare m).card ≤
      6 * (5 * X).sqrt := by
  classical
  let H := X.sqrt
  let t := (dyadicIndices (5 * X).sqrt).filter (fun k ↦ H ≤ (2 : ℕ) ^ k)
  let J (k : ℕ) := Ico (((2 ^ k : ℕ) ^ 2 + 1) - H) ((2 ^ k + 1) ^ 2)
  have hsubset : (s.filter fun x ↦ ∃ m ∈ Ioc x (x + H), InDyadicSquare m) ⊆
      t.biUnion J := by
    intro x hx
    obtain ⟨hxs, m, hm, k, hk⟩ := mem_filter.mp hx
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp (hs hxs)
    obtain ⟨hxm, hmx⟩ := mem_Ioc.mp hm
    have hdlo : (2 ^ k : ℕ) ^ 2 < m := hk.1
    have hdhi : m < (2 ^ k + 1 : ℕ) ^ 2 := hk.2
    have htlo : H ≤ (2 : ℕ) ^ k :=
      Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (hlo.trans_lt (hxm.trans hdhi)))
    have htup : (2 ^ k : ℕ) ^ 2 ≤ 5 * X := by
      have hH := Nat.sqrt_le_self X
      omega
    refine mem_biUnion.mpr ⟨k, mem_filter.mpr
      ⟨mem_dyadicIndices (Nat.le_sqrt'.mpr htup), htlo⟩, mem_Ico.mpr ⟨?_, hxm.trans hdhi⟩⟩
    omega
  calc
    _ ≤ #(t.biUnion J) := card_le_card hsubset
    _ ≤ ∑ k ∈ t, #(J k) := card_biUnion_le
    _ ≤ ∑ k ∈ t, 3 * (2 : ℕ) ^ k := by
      apply sum_le_sum
      intro k hk
      have hH := (mem_filter.mp hk).2
      simp only [J, Nat.card_Ico]
      have hsq : ((2 : ℕ) ^ k + 1) ^ 2 = (2 ^ k : ℕ) ^ 2 + 2 * (2 : ℕ) ^ k + 1 := by ring
      omega
    _ ≤ ∑ k ∈ dyadicIndices (5 * X).sqrt, 3 * (2 : ℕ) ^ k :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _
    _ ≤ _ := by
      rw [← mul_sum]
      have := sum_dyadicIndices_le (Nat.sqrt_pos.mpr (by omega : 0 < 5 * X))
      omega

private theorem sqrt_five_mul_le (X : ℕ) : Real.sqrt (5 * X : ℕ) ≤ 3 * Real.sqrt X := by
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 5)]
  exact mul_le_mul_of_nonneg_right
    ((Real.sqrt_le_iff).mpr (by norm_num)) (Real.sqrt_nonneg _)

private noncomputable def deletionMoment (a : ℕ → ℝ) (q : ℝ) (H : ℕ) (s : Finset ℕ) : ℝ :=
  ∑ x ∈ s, |shortDev a x H - shortDev (deleteDyadic a) x H| ^ q

private theorem deletionMoment_bound {a : ℕ → ℝ} {C q : ℝ} (ha : 0 ≤ a)
    (h : MassBound a C) (hq : 0 < q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ X : ℕ, 0 < X → ∀ s ⊆ Ico X (4 * X),
      deletionMoment a q X.sqrt s ≤ B * (X : ℝ) ^ ((q + 1) / 2) := by
  classical
  obtain ⟨D, hD, hmass⟩ := massBound_uniform ha h
  refine ⟨18 * (6 * D) ^ q, by positivity, fun X hX s hs ↦ ?_⟩
  let H := X.sqrt
  let t := s.filter fun x ↦ ∃ m ∈ Ioc x (x + H), InDyadicSquare m
  have hcard : (t.card : ℝ) ≤ 18 * Real.sqrt X := calc
    _ ≤ 6 * ((5 * X).sqrt : ℝ) := by exact_mod_cast deletionCenters_card_le hX hs
    _ ≤ 6 * Real.sqrt (5 * X : ℕ) :=
      mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by norm_num)
    _ ≤ _ := by linarith only [sqrt_five_mul_le X]
  have hterm : ∀ x ∈ s, |shortDev a x H - shortDev (deleteDyadic a) x H| ≤
      6 * D * Real.sqrt X := by
    intro x hx
    obtain ⟨_, hu⟩ := mem_Ico.mp (hs hx)
    rw [shortDev_sub_deleteDyadic, abs_of_nonneg (sum_nonneg fun m _ ↦ deletedWeight_nonneg ha m)]
    calc
      _ ≤ ∑ m ∈ Iic (5 * X), deletedWeight a m := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun m _ _ ↦ deletedWeight_nonneg ha m
        intro m hm
        have hmh := (mem_Ioc.mp hm).2
        have hH : H ≤ X := Nat.sqrt_le_self X
        exact mem_Iic.mpr (by omega)
      _ ≤ 2 * D * Real.sqrt (5 * X : ℕ) := sum_deletedWeight_le ha hD hmass (by omega)
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left (sqrt_five_mul_le X) (show 0 ≤ 2 * D by positivity)
        linarith only [this]
  calc
    _ = ∑ x ∈ t, |shortDev a x H - shortDev (deleteDyadic a) x H| ^ q := by
      symm
      refine sum_subset (filter_subset _ _) fun x hx hxt ↦ ?_
      rw [shortDev_sub_deleteDyadic, sum_eq_zero, abs_zero, Real.zero_rpow hq.ne']
      intro m hm
      exact deletedWeight_eq_zero fun hd ↦ hxt (mem_filter.mpr ⟨hx, m, hm, hd⟩)
    _ ≤ ∑ _x ∈ t, (6 * D * Real.sqrt X) ^ q := by
      apply sum_le_sum
      intro x hx
      exact Real.rpow_le_rpow (abs_nonneg _) (hterm x (mem_filter.mp hx).1) hq.le
    _ ≤ (18 * Real.sqrt X) * (6 * D * Real.sqrt X) ^ q := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      have hXR : (0 : ℝ) < X := by exact_mod_cast hX
      rw [Real.mul_rpow (by positivity : 0 ≤ 6 * D) (Real.sqrt_nonneg _),
        Real.sqrt_eq_rpow, ← Real.rpow_mul hXR.le,
        show (q + 1) / 2 = 1 / 2 + 1 / 2 * q by ring, Real.rpow_add hXR]
      ring

/-- The moment of the change in block deviations is at most of persistence-scale order. -/
theorem blockMoment_deletion_isBigO {a : ℕ → ℝ} {C q : ℝ} (ha : 0 ≤ a) (h : MassBound a C)
    (hq : 0 < q) :
    (fun X : ℕ ↦ ∑ x ∈ Ico X (3 * X), |shortDev a x (Nat.sqrt X) -
      shortDev (deleteDyadic a) x (Nat.sqrt X)| ^ q) =O[atTop]
      fun X : ℕ ↦ (X : ℝ) ^ ((q + 1) / 2) := by
  obtain ⟨B, _, hB⟩ := deletionMoment_bound ha h hq
  apply IsBigO.of_bound B
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact hB X hX _ fun _ hx ↦
    mem_Ico.mpr ⟨(mem_Ico.mp hx).1, (mem_Ico.mp hx).2.trans_le (by omega)⟩

private theorem root_windowMoment_triangle {a b : ℕ → ℝ} {q : ℝ} (hq : 1 ≤ q) (H y L : ℕ) :
    windowMoment a q H y L ^ (1 / q) ≤ windowMoment b q H y L ^ (1 / q) +
      (∑ x ∈ Ico y (y + L), |shortDev a x H - shortDev b x H| ^ q) ^ (1 / q) := by
  have he (x : ℕ) : shortDev b x H + (shortDev a x H - shortDev b x H) =
      shortDev a x H := by ring
  simpa only [windowMoment, he] using
    Real.Lp_add_le (Ico y (y + L)) (fun x ↦ shortDev b x H)
      (fun x ↦ shortDev a x H - shortDev b x H) hq

/-- Moment asymptotics of order at least one are stable above the deletion scale. -/
theorem blockMoment_deleteDyadic_asymptotic {a : ℕ → ℝ} {C q : ℝ} {f : ℕ → ℝ} (ha : 0 ≤ a)
    (h : MassBound a C) (hq : 1 ≤ q) (hf0 : ∀ᶠ X : ℕ in atTop, 0 ≤ f X)
    (hf : (fun X : ℕ ↦ (X : ℝ) ^ ((q + 1) / 2)) =o[atTop] f)
    (hm : (fun X : ℕ ↦ blockMoment a q X - f X) =o[atTop] f) :
    (fun X : ℕ ↦ blockMoment (deleteDyadic a) q X - f X) =o[atTop] f := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hfpos : ∀ᶠ X in atTop, 0 < f X := by
    filter_upwards [hf0, hf.def zero_lt_one, eventually_gt_atTop (0 : ℕ)] with X h0 hb hX
    have hXR : (0 : ℝ) < X := by exact_mod_cast hX
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg h0, one_mul] at hb
    exact (Real.rpow_pos_of_pos hXR _).trans_le hb
  let A := blockMoment a q
  let A' := blockMoment (deleteDyadic a) q
  let E (X : ℕ) := deletionMoment a q X.sqrt (Ico X (X + 2 * X))
  have hE : E =o[atTop] f := by
    have he := (blockMoment_deletion_isBigO ha h hq0).trans_isLittleO hf
    simpa only [E, deletionMoment, show ∀ X : ℕ, X + 2 * X = 3 * X by omega] using he
  have hA : Tendsto (fun X ↦ A X / f X) atTop (nhds 1) := by
    refine (show Tendsto (fun X ↦ (A X - f X) / f X + 1) atTop (nhds 1) by
      simpa only [zero_add] using hm.tendsto_div_nhds_zero.add_const 1).congr' ?_
    filter_upwards [hfpos] with X hX
    rw [sub_div, div_self hX.ne', sub_add_cancel]
  let u (X : ℕ) := (A X / f X) ^ (1 / q)
  let v (X : ℕ) := (A' X / f X) ^ (1 / q)
  let e (X : ℕ) := (E X / f X) ^ (1 / q)
  have hu : Tendsto u atTop (nhds 1) := by
    simpa only [u, Real.one_rpow] using hA.rpow_const (p := 1 / q) (Or.inr (by positivity))
  have he : Tendsto e atTop (nhds 0) :=
    hE.tendsto_div_nhds_zero.rpow_const_nhds_zero (one_div_pos.mpr hq0)
  have hb : ∀ᶠ X in atTop, u X - e X ≤ v X ∧ v X ≤ u X + e X := by
    filter_upwards [hfpos] with X hX
    have h1 := root_windowMoment_triangle (a := a) (b := deleteDyadic a) hq X.sqrt X (2 * X)
    have h2 := root_windowMoment_triangle (a := deleteDyadic a) (b := a) hq X.sqrt X (2 * X)
    simp_rw [abs_sub_comm (shortDev (deleteDyadic a) _ _) (shortDev a _ _)] at h2
    have hA0 : 0 ≤ A X := by dsimp [A, blockMoment, windowMoment]; positivity
    have hA'0 : 0 ≤ A' X := by dsimp [A', blockMoment, windowMoment]; positivity
    have hE0 : 0 ≤ E X := by dsimp [E, deletionMoment]; positivity
    have hd := Real.rpow_pos_of_pos hX (1 / q)
    simp only [u, v, e, Real.div_rpow hA0 hX.le, Real.div_rpow hA'0 hX.le,
      Real.div_rpow hE0 hX.le, ← sub_div, ← add_div, div_le_div_iff_of_pos_right hd]
    change A X ^ (1 / q) - E X ^ (1 / q) ≤ A' X ^ (1 / q) ∧
      A' X ^ (1 / q) ≤ A X ^ (1 / q) + E X ^ (1 / q)
    exact ⟨sub_le_iff_le_add.mpr h1, h2⟩
  have hv : Tendsto v atTop (nhds 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hu.sub he) (by simpa only [add_zero] using hu.add he)
    (hb.mono fun _ hx ↦ hx.1) (hb.mono fun _ hx ↦ hx.2)
  have hA' : Tendsto (fun X ↦ A' X / f X) atTop (nhds 1) := by
    refine (show Tendsto (fun X ↦ v X ^ q) atTop (nhds 1) by
      simpa only [Real.one_rpow] using hv.rpow_const (p := q) (Or.inr hq0.le)).congr' ?_
    filter_upwards [hfpos] with X hX
    have hA'0 : 0 ≤ A' X := by dsimp [A', blockMoment, windowMoment]; positivity
    change ((A' X / f X) ^ (1 / q)) ^ q = A' X / f X
    rw [← Real.rpow_mul (div_nonneg hA'0 hX.le), one_div_mul_cancel hq0.ne', Real.rpow_one]
  refine isLittleO_of_tendsto' (hfpos.mono fun _ hX hz ↦ (hX.ne' hz).elim) ?_
  refine (show Tendsto (fun X ↦ A' X / f X - 1) atTop (nhds 0) by
    simpa only [sub_self] using hA'.sub_const 1).congr' ?_
  filter_upwards [hfpos] with X hX
  rw [sub_div, div_self hX.ne']

private theorem gaussianScale_nonneg (q : ℝ) (X : ℕ) : 0 ≤ gaussianScale q X :=
  mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Real.rpow_nonneg (Real.log_natCast_nonneg _) _)

/-- Gaussian moment asymptotics of order one through two do not force eventual prime mass. -/
theorem not_forall_legendre_of_gaussian_moment {q c C : ℝ} (hq : 1 ≤ q) (hq2 : q ≤ 2) (hc : 0 < c)
    {a₀ : ℕ → ℝ} (ha₀ : 0 ≤ a₀) (hmass : MassBound a₀ C)
    (hm : (fun X : ℕ ↦ blockMoment a₀ q X - c * gaussianScale q X) =o[atTop]
      fun X ↦ c * gaussianScale q X) :
    ¬ ∀ a : ℕ → ℝ, 0 ≤ a → MassBound a C →
      (fun X : ℕ ↦ blockMoment a q X - c * gaussianScale q X) =o[atTop]
        (fun X ↦ c * gaussianScale q X) → ∀ᶠ n : ℕ in atTop, 0 < primeMass a n := by
  intro hall
  have hm' := blockMoment_deleteDyadic_asymptotic ha₀ hmass hq
    (Eventually.of_forall fun X ↦ mul_nonneg hc.le (gaussianScale_nonneg q X))
    ((isLittleO_gaussianScale (zero_le_one.trans hq) hq2).const_mul_right hc.ne') hm
  exact (frequently_primeMass_deleteDyadic_eq_zero a₀)
    ((hall _ (deleteDyadic_nonneg ha₀) (massBound_deleteDyadic ha₀ hmass) hm').mono
      fun _ hn hz ↦ hn.ne' hz)

/-- With Gaussian moment asymptotics of order one through two, von Mangoldt weights permit a
deletion preserving those asymptotics and the linear mass bound while erasing infinitely many
square intervals. -/
theorem vonMangoldt_gaussian_moment_barrier {q c : ℝ} (hq : 1 ≤ q) (hq2 : q ≤ 2) (hc : 0 < c)
    (hm : (fun X : ℕ ↦ blockMoment ArithmeticFunction.vonMangoldt q X - c * gaussianScale q X)
      =o[atTop] fun X ↦ c * gaussianScale q X) :
    let a := deleteDyadic ArithmeticFunction.vonMangoldt
    0 ≤ a ∧ a ≤ ArithmeticFunction.vonMangoldt ∧ MassBound a 200 ∧
    (fun X : ℕ ↦ blockMoment a q X - c * gaussianScale q X) =o[atTop]
      (fun X ↦ c * gaussianScale q X) ∧
    ∃ᶠ n : ℕ in atTop, primeMass a n = 0 := by
  have ha : 0 ≤ (ArithmeticFunction.vonMangoldt : ℕ → ℝ) :=
    fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg
  exact ⟨deleteDyadic_nonneg ha, deleteDyadic_le ha,
    massBound_deleteDyadic ha massBound_vonMangoldt,
    blockMoment_deleteDyadic_asymptotic ha massBound_vonMangoldt hq
      (Eventually.of_forall fun X ↦ mul_nonneg hc.le (gaussianScale_nonneg q X))
      ((isLittleO_gaussianScale (zero_le_one.trans hq) hq2).const_mul_right hc.ne') hm,
    frequently_primeMass_deleteDyadic_eq_zero _⟩

/-- A Gaussian upper bound on local windows of length at most `X` survives deletion when
the Gaussian scale for those windows dominates the persistence scale. -/
theorem local_windowMoment_deleteDyadic {a : ℕ → ℝ} {C q K : ℝ} (ha : 0 ≤ a)
    (h : MassBound a C) (hq : 1 ≤ q) {L : ℕ → ℕ}
    (hLX : ∀ᶠ X : ℕ in atTop, L X ≤ X)
    (hbig : (fun X : ℕ ↦ (X : ℝ) ^ ((q + 1) / 2)) =O[atTop]
      fun X : ℕ ↦ (L X : ℝ) * (Real.sqrt X * Real.log X) ^ (q / 2))
    (hw : ∀ᶠ X : ℕ in atTop, ∀ y : ℕ, X ≤ y → y ≤ 3 * X →
      windowMoment a q (Nat.sqrt X) y (L X) ≤ K * L X * (Real.sqrt X * Real.log X) ^ (q / 2)) :
    ∃ K' : ℝ, ∀ᶠ X : ℕ in atTop, ∀ y : ℕ, X ≤ y → y ≤ 3 * X →
      windowMoment (deleteDyadic a) q (Nat.sqrt X) y (L X) ≤
        K' * L X * (Real.sqrt X * Real.log X) ^ (q / 2) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  obtain ⟨B, hB0, hB⟩ := deletionMoment_bound ha h hq0
  obtain ⟨b, hb⟩ := hbig.bound
  let k : ℝ := max K 0
  let d : ℝ := B * max b 0
  let G (X : ℕ) := (L X : ℝ) * (Real.sqrt X * Real.log X) ^ (q / 2)
  have hk : 0 ≤ k := le_max_right _ _
  have hd : 0 ≤ d := mul_nonneg hB0 (le_max_right _ _)
  refine ⟨(k ^ (1 / q) + d ^ (1 / q)) ^ q, ?_⟩
  filter_upwards [hLX, hb, hw, eventually_gt_atTop (0 : ℕ)] with X hLX hb hw hX
  intro y hy hy'
  have hG : 0 ≤ G X := mul_nonneg (Nat.cast_nonneg _)
    (Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.log_natCast_nonneg _)) _)
  change ‖(X : ℝ) ^ ((q + 1) / 2)‖ ≤ b * ‖G X‖ at hb
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hG] at hb
  have hb' := hb.trans (mul_le_mul_of_nonneg_right (le_max_left b 0) hG)
  have hw' : windowMoment a q X.sqrt y (L X) ≤ k * G X := calc
    _ ≤ K * G X := by simpa only [G, mul_assoc] using hw y hy hy'
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left K 0) hG
  have hs : Ico y (y + L X) ⊆ Ico X (4 * X) := by
    intro x hx
    obtain ⟨hl, hu⟩ := mem_Ico.mp hx
    exact mem_Ico.mpr ⟨hy.trans hl, by omega⟩
  have he : deletionMoment a q X.sqrt (Ico y (y + L X)) ≤ d * G X := calc
    _ ≤ B * (X : ℝ) ^ ((q + 1) / 2) := hB X hX _ hs
    _ ≤ d * G X := by
      simpa only [d, mul_assoc] using mul_le_mul_of_nonneg_left hb' hB0
  have ht := root_windowMoment_triangle (a := deleteDyadic a) (b := a) hq X.sqrt y (L X)
  simp_rw [abs_sub_comm (shortDev (deleteDyadic a) _ _) (shortDev a _ _)] at ht
  change _ ≤ windowMoment a q X.sqrt y (L X) ^ (1 / q) +
    deletionMoment a q X.sqrt (Ico y (y + L X)) ^ (1 / q) at ht
  have hroot := ht.trans (add_le_add (Real.rpow_le_rpow (by unfold windowMoment; positivity)
    hw' (by positivity)) (Real.rpow_le_rpow (by unfold deletionMoment; positivity)
    he (by positivity)))
  rw [Real.mul_rpow hk hG, Real.mul_rpow hd hG, ← add_mul] at hroot
  have hv0 : 0 ≤ windowMoment (deleteDyadic a) q X.sqrt y (L X) := by
    unfold windowMoment
    positivity
  have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg hv0 _) hroot hq0.le
  rw [Real.mul_rpow (show 0 ≤ k ^ (1 / q) + d ^ (1 / q) by positivity)
    (Real.rpow_nonneg hG _)] at hfinal
  simp only [one_div, Real.rpow_inv_rpow hv0 hq0.ne', Real.rpow_inv_rpow hG hq0.ne'] at hfinal
  simpa only [G, mul_assoc, one_div] using hfinal

end LegendreConjecture

/-- info: 'LegendreConjecture.massBound_vonMangoldt' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.massBound_vonMangoldt

/-- info: 'LegendreConjecture.massBound_deleteDyadic' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.massBound_deleteDyadic

/-- info: 'LegendreConjecture.deletedMass_isBigO' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.deletedMass_isBigO

/-- info: 'LegendreConjecture.globalError_deleteDyadic' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.globalError_deleteDyadic

/-- info: 'LegendreConjecture.blockMoment_deletion_isBigO' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.blockMoment_deletion_isBigO

/-- info: 'LegendreConjecture.blockMoment_deleteDyadic_asymptotic' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.blockMoment_deleteDyadic_asymptotic

/-- info: 'LegendreConjecture.not_forall_legendre_of_gaussian_moment' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.not_forall_legendre_of_gaussian_moment

/-- info: 'LegendreConjecture.vonMangoldt_gaussian_moment_barrier' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.vonMangoldt_gaussian_moment_barrier

/-- info: 'LegendreConjecture.local_windowMoment_deleteDyadic' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.local_windowMoment_deleteDyadic
