module

public import LegendreConjecture.MovingRadicalRows
import LegendreConjecture.SpacingRadical
public import RationalFour
import ExceptionalDirections
import PolynomialResidue

/-! Three shifts from four-term abc. At an exceptional tuple, reducing
modulo x either bounds x or forces the spacing ratio into a finite set. -/

public section

namespace LegendreConjecture.Checked

open RowGeometry Real

private theorem convert_height {x K c W b : ℕ} {C : ℝ} {M : ℕ}
    (hx : 0 < x) (hK : 3 ≤ K) (hc : 0 < c) (hW : 0 < W)
    (hcK : c ≤ K ^ 3) (hb : x ^ 2 ≤ b) (hM : C ≤ (M : ℝ) * log 2)
    (h : 8 * log b ≤ 9 * log ((c * W ^ 2).primeFactors.prod id : ℕ) + 8 * log c + C) :
    x ^ 7 ≤ (K + 1) ^ (M + 51) * W.primeFactors.prod id ^ 4 := by
  let R := W.primeFactors.prod id
  have hR : 0 < R := by rw [show R = _ from primeFactors_prod_eq_radical W]; exact Nat.radical_pos _
  have hrad : (c * W ^ 2).primeFactors.prod id ≤ c * R := by
    have hs : (c * W ^ 2).primeFactors ⊆ (c * R).primeFactors := by
      rw [Nat.primeFactors_mul hc.ne' (pow_ne_zero 2 hW.ne'), Nat.primeFactors_pow _ (by decide),
        Nat.primeFactors_mul hc.ne' hR.ne', show R = _ from primeFactors_prod_eq_radical W,
        Nat.primeFactors_radical]
    exact Nat.le_of_dvd (Nat.mul_pos hc hR)
      ((Finset.prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd _))
  have hradpos : 0 < (c * W ^ 2).primeFactors.prod id := by
    rw [primeFactors_prod_eq_radical]; exact Nat.radical_pos _
  have hx' : 0 < (x : ℝ) := by exact_mod_cast hx
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  have hr' : 0 < (R : ℝ) := by exact_mod_cast hR
  have hl := log_le_log (pow_pos hx' 2) (show (x : ℝ)^2 ≤ b by exact_mod_cast hb)
  have hr := log_le_log (Nat.cast_pos.mpr hradpos)
    (show (((c * W ^ 2).primeFactors.prod id : ℕ) : ℝ) ≤ (c : ℝ) * R by exact_mod_cast hrad)
  have hk := log_le_log hc' (show (c : ℝ) ≤ ((K : ℝ) + 1) ^ 3 by
    exact_mod_cast hcK.trans (Nat.pow_le_pow_left (Nat.le_succ _) 3))
  have h2 := log_le_log (by norm_num : (0 : ℝ) < 2)
    (show (2 : ℝ) ≤ K + 1 by exact_mod_cast (show 2 ≤ K + 1 by omega))
  rw [log_pow] at hl hk
  rw [log_mul hc'.ne' hr'.ne'] at hr
  change x ^ 7 ≤ (K + 1) ^ (M + 51) * R ^ 4
  suffices (x : ℝ)^7 ≤ ((K : ℝ) + 1)^(M+51) * (R : ℝ)^4 by exact_mod_cast this
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
  push_cast at hl hk ⊢
  have hm := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M)
  have hn := log_nonneg (show (1 : ℝ) ≤ x by exact_mod_cast hx)
  have hk' : 0 ≤ log ((K : ℝ) + 1) := log_nonneg (by simp)
  linarith only [h, hM, hl, hr, hk, hm, hn, hk', mul_nonneg (Nat.cast_nonneg M) hk']

private theorem reduced_direction {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∃ u v r : ℕ, 0 < u ∧ 0 < v ∧ 0 < r ∧ p = u * r ∧ q = v * r ∧
      u + v = (-(p : ℚ) / ↑(p + q : ℕ)).den := by
  obtain ⟨r,u,v,hr,huv,hp',hq'⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left q hp)
  have hu : 0 < u := Nat.pos_of_mul_pos_right (hp' ▸ hp : 0 < u * r)
  have hv : 0 < v := Nat.pos_of_mul_pos_right (hq' ▸ hq : 0 < v * r)
  refine ⟨u,v,r,hu,hv,hr,hp',hq',?_⟩
  have he : -(p : ℚ) / ↑(p + q : ℕ) = ((-(u : ℤ) : ℤ) : ℚ) / (((u+v : ℕ) : ℤ) : ℚ) := by
    rw [hp',hq']
    push_cast
    field_simp
  rw [he]
  exact Int.ofNat_inj.mp (Rat.den_div_eq_of_coprime
    (a := -(u : ℤ)) (b := ↑(u + v : ℕ)) (by positivity) (by
      simpa only [Int.natAbs_neg, Int.natAbs_natCast] using Nat.coprime_self_add_right.mpr huv)).symm

private def coordinates (x p q : ℕ) : Fin 4 → ℚ :=
  ![↑(q * x ^ 2), ↑(p * (x + (p + q)) ^ 2), -↑((p + q) * (x + p) ^ 2), -↑(p * q * (p + q))]

private theorem exceptional_case (P : MvPolynomial (Fin 3) ℚ) (hp0 : P ≠ 0)
    (hh : P.IsHomogeneous P.totalDegree) :
    ∃ C : ℕ, ∀ x p q K : ℕ, 0 < x → 0 < p → 0 < q → 3 ≤ K → p + q ≤ K →
      MvPolynomial.eval (coordinates x p q ∘ Fin.castSucc) P = 0 →
      x ^ 7 ≤ (K + 1) ^ C * (x * (x+p) * (x+(p+q))).primeFactors.prod id ^ 4 := by
  classical
  obtain ⟨Q,S,hQ,hS⟩ := exceptional_directions P hp0 hh
  obtain ⟨A,hA⟩ := polynomial_residue Q
  obtain ⟨B,hB⟩ := spacing_radical_bound classicalAbc (∑ t ∈ S, t.den)
  refine ⟨max (A*7) B, ?_⟩
  intro x p q K hx hp hq hK hsum hzero
  let d := p + q
  have hd : 0 < d := Nat.add_pos_left hp q
  let a : Fin 3 → ℤ := ![↑(q*x^2), ↑(p*(x+d)^2), -↑(d*(x+p)^2)]
  let b : Fin 3 → ℤ := ![0, ↑(p*d^2), -↑(d*p^2)]
  have ha : MvPolynomial.eval (fun i ↦ (a i : ℚ)) Q = 0 := by
    have he : (fun i ↦ (a i : ℚ)) = coordinates x p q ∘ Fin.castSucc := by
      funext i
      fin_cases i <;> simp [a, coordinates, d, Fin.castSucc]
    rw [he]
    exact hQ _ (by change (↑(q * x ^ 2) : ℚ) ≠ 0; positivity) hzero
  have hpk : p ≤ K := by omega
  have hdk : d ≤ K := hsum
  by_cases hb : MvPolynomial.eval (fun i ↦ (b i : ℚ)) Q = 0
  · have he : (fun i ↦ (b i : ℚ)) = ![0, ↑(p*d^2), -↑(d*p^2)] := by
      funext i; fin_cases i <;> simp [b]
    rw [he] at hb
    have hs := hS _ _ (by positivity) hb
    have heq : -(↑(d*p^2 : ℕ) : ℚ) / ↑(p*d^2 : ℕ) = -(p : ℚ) / (d : ℚ) := by
      push_cast; field_simp
    rw [heq] at hs
    obtain ⟨u,v,r,hu,hv,hr,hpu,hqv,hden⟩ := reduced_direction hp hq
    have hd' : u + v ≤ ∑ t ∈ S, t.den := hden.le.trans (Finset.single_le_sum
      (f := fun t : ℚ ↦ t.den) (fun _ _ ↦ Nat.zero_le _) hs)
    have hbnd := hB x K 0 u v r hx hK hu hv hr hd' (by rw [add_mul, ← hpu, ← hqv]; omega)
    simp only [Nat.add_zero, add_mul u v r, ← hpu, ← hqv] at hbnd
    exact hbnd.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))
  · have hdvd : ∀ i, (x : ℤ) ∣ a i - b i := by
      intro i
      fin_cases i <;> simp [a,b]
      · exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _
      · exact ⟨p * ((x : ℤ) + 2 * d), by ring⟩
      · exact ⟨- (d : ℤ) * ((x : ℤ) + 2 * p), by ring⟩
    have hsmall : ∀ i, (b i).natAbs ≤ K ^ 3 := by
      intro i
      fin_cases i <;> simp [b]
      · exact (Nat.mul_le_mul hpk (Nat.pow_le_pow_left hdk 2)).trans_eq (by ring)
      · exact (Nat.mul_le_mul hdk (Nat.pow_le_pow_left hpk 2)).trans_eq (by ring)
    have hle := Nat.pow_le_pow_left (hA x K a b hK hdvd hsmall ha hb) 7
    rw [← pow_mul] at hle
    refine (hle.trans (Nat.pow_le_pow_right (by omega) (le_max_left (A * 7) B))).trans ?_
    apply Nat.le_mul_of_pos_right
    rw [primeFactors_prod_eq_radical]
    exact pow_pos (Nat.radical_pos _) 4

/-- All distinct triples, with no bound on the reduced spacing ratio. -/
theorem moving_radical : ∃ C, MovingRadicalHypothesis C := by
  obtain ⟨P,C,hp0,hh,habc⟩ := integer_four_term
  obtain ⟨A,hA⟩ := exceptional_case P hp0 hh
  obtain ⟨M,hM⟩ := exists_nat_gt (C / log 2)
  have hc := ((div_lt_iff₀ (log_pos (by norm_num : (1 : ℝ) < 2))).mp hM).le
  refine ⟨max A (M + 51), movingRadical_of_ordered ?_⟩
  intro x p q K hx hp hq hK hsum
  by_cases hzero : MvPolynomial.eval (coordinates x p q ∘ Fin.castSucc) P = 0
  · exact (hA x p q K hx hp hq hK hsum hzero).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
  let d := p + q
  let y := x + p
  let z := x + d
  let W := x * y * z
  let c := p * q * d
  have hd : 0 < d := by unfold d; omega
  have hy : 0 < y := by unfold y; omega
  have hz : 0 < z := by unfold z; omega
  have hW : 0 < W := by unfold W; positivity
  have hcp : 0 < c := by unfold c; positivity
  have hcK : c ≤ K ^ 3 := by
    unfold c
    exact (Nat.mul_le_mul (Nat.mul_le_mul (by omega : p ≤ K) (by omega : q ≤ K)) hsum).trans_eq
      (by ring)
  have hb : x ^ 2 ≤ q * x ^ 2 := Nat.le_mul_of_pos_left _ hq
  have hsum' : (∑ i, coordinates x p q i) = 0 := by
    simp [Fin.sum_univ_succ, coordinates]
    ring
  have hne : ∀ i, coordinates x p q i ≠ 0 := by
    intro i
    fin_cases i
    · change (↑(q * x ^ 2) : ℚ) ≠ 0
      positivity
    · change (↑(p * z ^ 2) : ℚ) ≠ 0
      positivity
    · change -(↑(d * y ^ 2) : ℚ) ≠ 0
      exact neg_ne_zero.mpr (by positivity)
    · change -(c : ℚ) ≠ 0
      exact neg_ne_zero.mpr (by positivity)
  have hdvd : ∀ i, ∃ t : ℤ, coordinates x p q i = (t : ℚ) ∧ t.natAbs ∣ c * W ^ 2 := by
    intro i
    fin_cases i
    · exact ⟨↑(q*x^2), by simp [coordinates], by
        rw [Int.natAbs_natCast]
        exact ⟨p*d*y^2*z^2, by unfold c W; ring⟩⟩
    · exact ⟨↑(p*z^2), by simp [coordinates, z, d], by
        rw [Int.natAbs_natCast]
        exact ⟨q*d*x^2*y^2, by unfold c W; ring⟩⟩
    · exact ⟨-↑(d*y^2), by simp [coordinates, d, y], by
        rw [Int.natAbs_neg, Int.natAbs_natCast]
        exact ⟨p*q*x^2*z^2, by unfold c W; ring⟩⟩
    · exact ⟨-↑c, by simp [coordinates, c, d], by simp⟩
  have h := habc (coordinates x p q) (q*x^2) c (c * W^2) (by positivity)
    hcp (by positivity) rfl rfl hsum' hne hdvd hzero
  exact (convert_height hx hK hcp hW hcK hb hc h).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

/-- There is one exponent controlling all strips. No radical premise remains. -/
theorem three_failed_rows :
    ∃ D : ℕ, ∀ n T : ℕ, T < n → (T ^ 2 / (n - T) + 4) ^ D < n →
      (failedRows n T).card ≤ 3 := by
  obtain ⟨C, hC⟩ := moving_radical
  exact ⟨8 * (C + 6) + 6, fun _ _ ↦ failed_rows_card_le_three_of_moving_radical hC⟩

end LegendreConjecture.Checked

/-- info: 'LegendreConjecture.Checked.moving_radical' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.moving_radical

/-- info: 'LegendreConjecture.Checked.three_failed_rows' depends on axioms:
    [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LegendreConjecture.Checked.three_failed_rows
