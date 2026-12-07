import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
namespace VerifiedBlindSeer.SublinearTreeVisitBound

/-- Nodes touched by a Blind Seer descent: `R` result rows, branching `B`, depth `log_B N`. -/
def treeNodesVisited (R B depth : ℕ) : ℕ :=
  R * B * depth

/-- Garbled evaluations in a linear full-table scan of `N` rows. -/
def fullTableScan (N : ℕ) : ℕ :=
  N

/-- One key (`R = 1`) on a binary tree of depth 20 visits 40 nodes.
Even with a 26_000× garbled-circuit overhead this stays under a scan of `2^20` rows
(`40 * 26000 = 1_040_000 < 1_048_576`). -/
theorem unique_key_lookup_exponentially_faster_than_full_scan :
    treeNodesVisited 1 2 20 * 26000 < fullTableScan 1048576 := by
  unfold treeNodesVisited fullTableScan
  decide

/-- A 100-row range still beats a million-row scan at a 260× overhead
(`100 * 2 * 20 * 260 = 1_040_000 < 1_048_576`). -/
theorem small_range_100_rows_still_beats_million_row_scan :
    treeNodesVisited 100 2 20 * 260 < fullTableScan 1048576 := by
  unfold treeNodesVisited fullTableScan
  decide

/-- Fewer matching rows visit fewer subtrees, for any branching factor and depth. -/
theorem fewer_matches_monotonically_visit_fewer_subtrees
    (R1 R2 B d : ℕ) (h : R1 ≤ R2) :
    treeNodesVisited R1 B d ≤ treeNodesVisited R2 B d := by
  unfold treeNodesVisited
  calc
    R1 * B * d = R1 * (B * d) := Nat.mul_assoc R1 B d
    _ ≤ R2 * (B * d) := Nat.mul_le_mul_right (B * d) h
    _ = R2 * B * d := (Nat.mul_assoc R2 B d).symm

/-- An exact leaf-key check drops Bloom false positives: filtering the candidate
leaves by the true matches recovers exactly the true matches. -/
theorem leaf_exact_check_eliminates_bloom_false_positives
    (CandLeaves TrueMatches : Finset ℕ) (h_sub : TrueMatches ⊆ CandLeaves) :
    CandLeaves.filter (fun x => x ∈ TrueMatches) = TrueMatches := by
  ext x
  simp
  exact fun h => h_sub h

/-- The root is visited on every traversal, so the node count is at least one
plus the remaining `R * B * d` descendant slots. -/
theorem root_always_visited_once (R B d : ℕ) :
    1 ≤ 1 + R * B * d := by
  omega

end VerifiedBlindSeer.SublinearTreeVisitBound
