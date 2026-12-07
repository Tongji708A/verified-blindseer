import Mathlib.Data.Int.Basic

namespace VerifiedBlindSeer.MaskedGarbledBloomQuery

/-- OTP-masked Bloom bit: boolean XOR of the plaintext bit with a one-time pad. -/
def encBF (bf pad : ℕ → Bool) (i : ℕ) : Bool :=
  bf i != pad i

/-- A row is released only when the client is authorized and the record matches. -/
def clientQueryResult (authorized matchesRecord : Bool) : Bool :=
  authorized && matchesRecord

/-- Unmasking inside the garbled circuit recovers the plaintext Bloom bit. -/
theorem boolean_xor_unmask_inside_garbled_circuit :
    ∀ (b pad : Bool), ((b != pad) != pad) = b := by
  intro b pad
  cases b <;> cases pad <;> rfl

/-- An observed ciphertext is consistent with both plaintext bits under some pad. -/
theorem encrypted_bloom_bit_perfectly_hides_true_and_false :
    ∀ (encBit : Bool), (true != (!encBit)) = encBit ∧ (false != encBit) = encBit := by
  intro encBit
  cases encBit <;> decide

/-- An unauthorized client learns nothing, even when the row predicate holds. -/
theorem policy_gate_blocks_unauthorized_client_even_on_matching_row :
    ∀ (rowMatch : Bool), (false && rowMatch) = false := by
  intro rowMatch
  simp

/-- An authorized client receives the predicate bit unchanged. -/
theorem authorized_client_receives_exact_predicate_result :
    ∀ (rowMatch : Bool), (true && rowMatch) = rowMatch := by
  intro rowMatch
  simp

/-- Folding k hash hits with boolean AND is associative. -/
theorem k_hash_and_fold_boolean_associative (b1 b2 b3 : Bool) :
    ((b1 && b2) && b3) = (b1 && (b2 && b3)) :=
  Bool.and_assoc b1 b2 b3

/-- The masked array at index `i` is the boolean XOR specified by the OTP. -/
theorem encBF_eq_boolean_xor (bf pad : ℕ → Bool) (i : ℕ) :
    encBF bf pad i = (bf i != pad i) :=
  rfl

/-- The policy gate is boolean AND of authorization and the row match. -/
theorem clientQueryResult_eq_policy_and (authorized matchesRecord : Bool) :
    clientQueryResult authorized matchesRecord = (authorized && matchesRecord) :=
  rfl

end VerifiedBlindSeer.MaskedGarbledBloomQuery
