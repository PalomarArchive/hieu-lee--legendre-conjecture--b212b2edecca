module

import all Init.Data.Nat.Lemmas
public import LegendreConjecture.Frontier.Oppermann
import Mathlib.Tactic.Linarith

/-! Small finite prefixes checked through Lean's kernel by bounded witness searches. -/

public section

namespace LegendreConjecture

/-- Each of the first 4096 open square intervals contains a prime. -/
theorem legendreThrough_4096 : LegendreThrough 4096 :=
  fun _ hn hN ↦ exists_prime_between_squares_of_le_4096 hn hN

set_option maxHeartbeats 0 in
-- Kernel reduction checks both half-intervals at all 256 indices.
set_option maxRecDepth 8192 in
private theorem pronic_offsets :
    Nat.allLTTR 256 (fun i _ ↦
      let n := i + 1
      (Nat.anyLTTR 128 fun d _ ↦
        let p := n ^ 2 + (d + 1)
        decide (p ≤ n * (n + 1)) && (p.gcd n.factorial == 1)) &&
      (Nat.anyLTTR 128 fun e _ ↦
        let p := n * (n + 1) + (e + 1)
        decide (p < (n + 1) ^ 2) && (p.gcd n.factorial == 1))) = true := by
  decide +kernel

/-- Both pronic halves of the first 256 square intervals contain a prime,
including the allowed right endpoint 2 in the first lower half. -/
theorem oppermannThrough_256 : OppermannThrough 256 := by
  intro n hn hN
  have h := Nat.allLTTR_eq_true.mp pronic_offsets (n - 1) (by omega)
  simp only [Nat.sub_add_cancel hn, Bool.and_eq_true, Nat.anyLTTR_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨d, _, hd, hdp⟩, ⟨e, _, he, hep⟩⟩ := h
  have hcell : n * (n + 1) < (n + 1) ^ 2 := by nlinarith
  have htri : n ^ 2 ≤ n * (n + 1) := by nlinarith
  have ha : n ^ 2 + (d + 1) ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2) :=
    ⟨by omega, hd.trans_lt hcell⟩
  have hb : n * (n + 1) + (e + 1) ∈ Set.Ioo (n ^ 2) ((n + 1) ^ 2) :=
    ⟨htri.trans_lt (by omega), he⟩
  exact ⟨⟨_, ⟨ha.1, hd⟩, (prime_iff_coprime_factorial hn ha).2 hdp⟩,
    ⟨_, ⟨by omega, he⟩, (prime_iff_coprime_factorial hn hb).2 hep⟩⟩

end LegendreConjecture
