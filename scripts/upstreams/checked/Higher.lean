module

public import GRH
meta import Replay

set_option maxHeartbeats 0 in
-- Reuse the checked arithmetic shared with the classical abc proof.
run_cmd CheckedInputs.replay "SharpHigherABC.ndjson" `OAI.NumberTheory.Vojta.Unbounded.sharp_higher_abc
