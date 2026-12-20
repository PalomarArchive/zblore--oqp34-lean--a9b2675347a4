/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Solution
public import OQP34.Controls

/-!
# Axioms

Fails if the proof of one of the four theorems of `Challenge.lean`, of one of the main results of
the library, of a control, or of the Tarski-Seidenberg theorem over `ℝ` comes to depend on
anything beyond Lean's three standard axioms.
-/

public section

/-- The Tarski-Seidenberg theorem over `ℝ`, from TauCeti. -/
theorem tarski_seidenberg_real {σ τ : Type} [Finite τ] {s : Set (σ ⊕ τ → ℝ)}
    (hs : TauCeti.IsSemialgebraic s) :
    TauCeti.IsSemialgebraic {x | ∃ y, Sum.elim x y ∈ s} :=
  hs.setOf_exists_sumElim

/-- info: 'QuantumCorrelations.theorem_A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms QuantumCorrelations.theorem_A

/-- info: 'QuantumCorrelations.theorem_A_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms QuantumCorrelations.theorem_A_closure

/-- info: 'QuantumCorrelations.theorem_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms QuantumCorrelations.theorem_B

/-- info: 'QuantumCorrelations.theorem_B_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms QuantumCorrelations.theorem_B_closure

/-- info: 'OQP34.not_isSemialgebraic_of_cq_subset_of_subset_cqc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.not_isSemialgebraic_of_cq_subset_of_subset_cqc

/-- info: 'OQP34.not_isSemialgebraic_cq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.not_isSemialgebraic_cq

/-- info: 'OQP34.not_isSemialgebraic_cqc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.not_isSemialgebraic_cqc

/-- info: 'OQP34.not_isSemialgebraic_cqa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.not_isSemialgebraic_cqa

/-- info: 'OQP34.not_isSemialgebraic_of_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.not_isSemialgebraic_of_three_le

/-- info: 'OQP34.not_isSemialgebraic_cqa_of_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.not_isSemialgebraic_cqa_of_three_le

/-- info: 'OQP34.not_isSemialgebraic_multi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.not_isSemialgebraic_multi

/-- info: 'OQP34.not_isSemialgebraic_multi_cq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.not_isSemialgebraic_multi_cq

/-- info: 'OQP34.not_isSemialgebraic_multi_cqc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.not_isSemialgebraic_multi_cqc

/-- info: 'OQP34.not_isSemialgebraic_multi_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.not_isSemialgebraic_multi_pair

/-- info: 'OQP34.not_isSemialgebraic_multi_pair_cq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.not_isSemialgebraic_multi_pair_cq

/-- info: 'OQP34.not_isSemialgebraic_multi_pair_cqc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.not_isSemialgebraic_multi_pair_cqc

/-- info: 'OQP34.not_isSemialgebraic_multi_of_subset_cqa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.not_isSemialgebraic_multi_of_subset_cqa

/-- info: 'OQP34.not_isSemialgebraic_multi_cqa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.not_isSemialgebraic_multi_cqa

/-- info: 'OQP34.not_isSemialgebraic_multi_pair_cqa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.not_isSemialgebraic_multi_pair_cqa

/-- info: 'OQP34.image_dropParties_cq_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.image_dropParties_cq_subset

/-- info: 'OQP34.multiFiniteTensorCorrelations_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.multiFiniteTensorCorrelations_subset

/-- info: 'OQP34.Controls.univ_semialg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.Controls.univ_semialg

/-- info: 'OQP34.Controls.empty_semialg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.Controls.empty_semialg

/-- info: 'OQP34.Controls.singleton_semialg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.Controls.singleton_semialg

/-- info: 'OQP34.Controls.local_semialg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.Controls.local_semialg

/-- info: 'OQP34.Controls.local_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.Controls.local_nonempty

/-- info: 'OQP34.Controls.multi_univ_semialg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.Controls.multi_univ_semialg

/-- info: 'OQP34.Controls.multi_empty_semialg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.Controls.multi_empty_semialg

/-- info: 'OQP34.Controls.multi_cq_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.Controls.multi_cq_nonempty

/-- info: 'OQP34.Controls.multi_cqc_empty_of_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.Controls.multi_cqc_empty_of_isEmpty

/-- info: 'OQP34.Controls.two_party_cq_consistency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.Controls.two_party_cq_consistency

/-- info: 'OQP34.Controls.two_party_cqc_consistency' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OQP34.Controls.two_party_cqc_consistency

/-- info: 'tarski_seidenberg_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms tarski_seidenberg_real
