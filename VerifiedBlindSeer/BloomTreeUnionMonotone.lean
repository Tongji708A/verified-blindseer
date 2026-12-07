import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic

namespace VerifiedBlindSeer.BloomTreeUnionMonotone

/-- A query matches a Bloom filter when every hash position is set. -/
def matchesBF (bf : ℕ → Bool) (hashes : Finset ℕ) : Prop :=
  ∀ h ∈ hashes, bf h = true

/-- A left-child match lifts through bitwise OR to the parent Bloom filter. -/
theorem left_child_match_implies_parent_union_match
    (leftBF rightBF : ℕ → Bool) (hashes : Finset ℕ)
    (h_left : matchesBF leftBF hashes) :
    matchesBF (fun i => leftBF i || rightBF i) hashes := by
  intro h hh
  simp [h_left h hh]

/-- A right-child match lifts through bitwise OR to the parent Bloom filter. -/
theorem right_child_match_implies_parent_union_match
    (leftBF rightBF : ℕ → Bool) (hashes : Finset ℕ)
    (h_right : matchesBF rightBF hashes) :
    matchesBF (fun i => leftBF i || rightBF i) hashes := by
  intro h hh
  simp [h_right h hh]

/-- Pruning a parent that misses the query is sound: neither child can match. -/
theorem zero_false_negatives_pruning_soundness
    (leftBF rightBF : ℕ → Bool) (hashes : Finset ℕ)
    (h_not : ¬ matchesBF (fun i => leftBF i || rightBF i) hashes) :
    ¬ matchesBF leftBF hashes ∧ ¬ matchesBF rightBF hashes := by
  constructor <;> intro hc <;> apply h_not <;>
    [exact left_child_match_implies_parent_union_match leftBF rightBF hashes hc;
     exact right_child_match_implies_parent_union_match leftBF rightBF hashes hc]

/-- A matching grandchild still matches the two-level OR of all four leaves. -/
theorem two_level_grandchild_match_propagates_to_root
    (leaf00 leaf01 leaf10 leaf11 : ℕ → Bool) (hashes : Finset ℕ)
    (h00 : matchesBF leaf00 hashes) :
    matchesBF (fun i => (leaf00 i || leaf01 i) || (leaf10 i || leaf11 i)) hashes := by
  intro h hh
  simp [h00 h hh]

/-- A conjunctive query is the union of the hash positions of its conjuncts. -/
theorem conjunctive_query_unions_hash_positions
    (bf : ℕ → Bool) (H1 H2 : Finset ℕ) :
    matchesBF bf (H1 ∪ H2) ↔ (matchesBF bf H1 ∧ matchesBF bf H2) := by
  unfold matchesBF
  constructor
  · intro h
    constructor <;> intro x hx <;> apply h <;> simp [hx]
  · intro ⟨h1, h2⟩ x hx
    simp at hx
    rcases hx with hx1 | hx2
    · exact h1 x hx1
    · exact h2 x hx2

end VerifiedBlindSeer.BloomTreeUnionMonotone
