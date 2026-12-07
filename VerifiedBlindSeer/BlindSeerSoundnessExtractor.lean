import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic

namespace VerifiedBlindSeer.BlindSeerSoundnessExtractor

/-- Bitwise AND of sibling Bloom filters drops a record present only in the left child. -/
theorem buggy_parent_bitwise_and_causes_false_negative_dropped_records :
    let leftBF : ℕ → Bool := fun _ => true
    let rightBF : ℕ → Bool := fun _ => false
    let buggyParent : ℕ → Bool := fun i => leftBF i && rightBF i
    leftBF 0 = true ∧ buggyParent 0 = false := by
  decide

/-- An all-ones filter matches every query hash, so the tree prunes nothing. -/
def satBF : ℕ → Bool := fun _ => true

theorem saturated_all_ones_bloom_filter_degenerates_to_full_tree_traversal
    (hashes : Finset ℕ) :
    ∀ h ∈ hashes, satBF h = true := by
  intro h _
  rfl

/-- Without a pad bit, inequality with `false` exposes the raw Bloom index bit. -/
theorem unmasked_plaintext_bloom_bits_leak_keyword_absence_to_server
    (bfBit : Bool) (pad : Bool) (hpad : pad = false) :
    (bfBit != pad) = bfBit := by
  rw [hpad]
  cases bfBit <;> rfl

/-- Bitwise OR keeps a left-child hit when the right sibling is empty. -/
theorem proper_or_merge_finds_left_child_despite_empty_right_sibling :
    (true || false) = true := by
  rfl

end VerifiedBlindSeer.BlindSeerSoundnessExtractor
