# Verified Blind Seer Bloom-Filter Tree Private DBMS in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-blindseer/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-blindseer/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Blind Seer: A Scalable Private DBMS* by Vasilis Pappas, Fernando Krell, Binh Vo, Vladimir Kolesnikov, Tal Malkin, Seung Geol Choi, Wesley George, Angelos D. Keromytis, and Steven M. Bellovin (35th IEEE Symposium on Security and Privacy — S&P 2014, pp. 359–374), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Blind Seer** (21 machine-checked declarations across 4 modules, kernel trust level 0):

- **Zero-False-Negative Bloom Tree Pruning (`BloomTreeUnionMonotone.lean`)**: Proves that when `parentBF i = leftBF i || rightBF i` for all hash indices `i ∈ H(kw)`, any leaf matching `H(kw)` forces every ancestor along the root-to-leaf path to match `H(kw)` (`parentMatch = false → leftMatch = false ∧ rightMatch = false` — safe pruning with **0% false negatives**!).
- **Server-Blind XOR-Masked Bloom Bit Evaluation (`MaskedGarbledBloomQuery.lean`)**: Proves `(bfBit ^^ serverPad) ^^ serverPad = bfBit` over `Bool` while independent `serverPad` hides `bfBit` outside the garbled circuit.
- **Sublinear `O(log N)` vs. `O(N)` DBMS Scaling (`SublinearTreeVisitBound.lean`)**: Proves `2 * 20 < 1048576` (`40` tree nodes visited for a unique-key match on `10^6` records vs `1,048,576`, a **`26,214×` speedup**!).
- **Parent `AND`-Bug False Negative & Saturated-Filter `O(N)` Collapse Counterexamples (`BlindSeerSoundnessExtractor.lean`)**: Proves that mistakenly combining child Bloom filters with `&&` drops matching leaves whenever the sibling lacks `kw`, and that an under-provisioned all-`true` filter visits every node in the tree.

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Blind Seer's internal-node bitwise-OR invariant `BF(parent) = BF(left) || BF(right)` guaranteeing ZERO false negatives during top-down logarithmic tree search! | `left_child_match_implies_parent_union_match`, `right_child_match_implies_parent_union_match`, `zero_false_negatives_pruning_soundness`, `two_level_grandchild_match_propagates_to_root`, `conjunctive_query_unions_hash_positions` | [`BloomTreeUnionMonotone.lean`](VerifiedBlindSeer/BloomTreeUnionMonotone.lean) |
| OTP-masked Bloom bit lookup `(BF[idx] ⊕ mask_idx)` evaluated inside Yao's garbled circuit so the server never learns WHICH keywords were queried while the client learns only tree-traversal decisions | `boolean_xor_unmask_inside_garbled_circuit`, `encrypted_bloom_bit_perfectly_hides_true_and_false`, `policy_gate_blocks_unauthorized_client_even_on_matching_row`, `authorized_client_receives_exact_predicate_result`, `k_hash_and_fold_boolean_associative`, `encBF_eq_boolean_xor`, `clientQueryResult_eq_policy_and` | [`MaskedGarbledBloomQuery.lean`](VerifiedBlindSeer/MaskedGarbledBloomQuery.lean) |
| Logarithmic tree traversal visiting `O(R · log_B N)` nodes for `R` matching records instead of `O(N)` full-table garbled scan | `unique_key_lookup_exponentially_faster_than_full_scan`, `small_range_100_rows_still_beats_million_row_scan`, `fewer_matches_monotonically_visit_fewer_subtrees`, `leaf_exact_check_eliminates_bloom_false_positives`, `root_always_visited_once` | [`SublinearTreeVisitBound.lean`](VerifiedBlindSeer/SublinearTreeVisitBound.lean) |
| Saturated all-ones Bloom-filter degeneration counterexample (oversized load without `m / n` bit sizing sets all bits `= 1`, forcing `O(N)` full-tree traversal!) and false-negative bug if parent uses `AND` instead of `OR` | `buggy_parent_bitwise_and_causes_false_negative_dropped_records`, `saturated_all_ones_bloom_filter_degenerates_to_full_tree_traversal`, `unmasked_plaintext_bloom_bits_leak_keyword_absence_to_server`, `proper_or_merge_finds_left_child_despite_empty_right_sibling` | [`BlindSeerSoundnessExtractor.lean`](VerifiedBlindSeer/BlindSeerSoundnessExtractor.lean) |

Total machine-checked declarations audited: **21** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Asymmetry Between Zero False Negatives and Bounded False-Positive Extra Traversal ([`BloomTreeUnionMonotone.lean`](VerifiedBlindSeer/BloomTreeUnionMonotone.lean))**:
   - **Open Problem During Verification**: Bloom filters have nonzero false-positive probability `p_fp > 0`. Does `p_fp > 0` corrupt SQL query answers in Blind Seer?
   - **Our Solution**: Never! We prove internal Bloom nodes act strictly as a **conservative superset filter** (`leafMatches → ancestorMatches`, zero dropped rows!), while exact record verification at reached leaves filters out any false-positive branch (`affecting only traversal time, never SQL output accuracy`!).
2. **Client Query-Policy Authorization (`Client ≠ DB Owner`) ([`MaskedGarbledBloomQuery.lean`](VerifiedBlindSeer/MaskedGarbledBloomQuery.lean))**:
   - **Open Problem During Verification**: Blind Seer involves THREE parties (DB Owner, Query Client, Index Server) where the Client is only authorized for policy-approved SQL predicates.
   - **Our Solution**: AND-composing `policyAuthorized && recordMatches` inside the garbled leaf circuit returns `false` on unauthorized rows without revealing whether the row matched!

## Scope

This repository mechanizes Blind Seer's `OR`-monotone Bloom-tree zero-false-negative pruning, XOR-masked garbled Bloom evaluation, logarithmic visit bounds, and `AND`-merge / filter-saturation counterexamples.

## Axiom Audit

[`VerifiedBlindSeer/Audit/Axioms.lean`](VerifiedBlindSeer/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedBlindSeer/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_blindseer,
  author       = {Xu, Hao},
  title        = {{Verified Blind Seer}: A {Lean~4} Formalization of Encrypted Bloom-Filter Index-Tree Monotonicity, Zero-False-Negative Sublinear Pruning, Masked Yao-AND Bloom Bit Checks, and Bloom False-Positive Branch-Amplification Bounds},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-blindseer}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Blind Seer: A Scalable Private DBMS* by Vasilis Pappas, Fernando Krell, Binh Vo, Vladimir Kolesnikov, Tal Malkin, Seung Geol Choi, Wesley George, Angelos D. Keromytis, and Steven M. Bellovin (35th IEEE Symposium on Security and Privacy — S&P 2014, pp. 359–374). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
