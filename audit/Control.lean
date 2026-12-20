/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Solution
public import OQP34.Controls

/-!
# Controls

Checks of the definitions in `Challenge.lean`, proved without the four theorems.

* `univ_semialgebraic`, `empty_semialgebraic`, `singleton_semialgebraic`: the set of all tables,
  the empty set and every set with one table are semialgebraic. So the theorems are not true
  because no set of tables is semialgebraic.
* `cq_nonempty`, `cq_subset_cqc`: for at least two parties with nonempty sets of settings and
  outcomes, `C_q` is not empty; and `C_q` is contained in `C_qc`. So the hypotheses of `theorem_A`
  and `theorem_B` on `C` can be met.
* `outcomes_needed`: if a party has no outcomes, while every party has a setting, then `C_qc` is
  empty (`cqc_empty`), so the empty set lies between `C_q` and `C_qc`, and it is semialgebraic.
  `settings_needed`: if a party has no settings, every set of tables is semialgebraic. So neither
  kind of `Nonempty` hypothesis can be dropped from `theorem_B`.

`OQP34/Controls.lean` has more, including that the set of classical tables with two parties, three
settings and three outcomes is semialgebraic, and that the definitions agree with PaperLib's
two-party ones.
-/

public section

namespace QuantumCorrelations.Control

open QuantumCorrelations

theorem univ_semialgebraic {n : ℕ} (X A : Fin n → Type*) :
    IsSemialgebraicTables (Set.univ : Set (Table X A)) :=
  isSemialgebraicTables_iff.2 (OQP34.Controls.multi_univ_semialg X A)

theorem empty_semialgebraic {n : ℕ} (X A : Fin n → Type*) :
    IsSemialgebraicTables (∅ : Set (Table X A)) :=
  isSemialgebraicTables_iff.2 (OQP34.Controls.multi_empty_semialg X A)

theorem singleton_semialgebraic {n : ℕ} {X A : Fin n → Type*} [∀ i, Finite (X i)]
    [∀ i, Finite (A i)] (p : Table X A) : IsSemialgebraicTables ({p} : Set (Table X A)) := by
  rw [isSemialgebraicTables_iff, OQP34.IsSemialgebraicMultiSet, Set.image_singleton]
  exact TauCeti.isSemialgebraic_singleton _

theorem cq_nonempty {m : ℕ} {X A : Fin (m + 2) → Type*} [∀ i, Fintype (A i)]
    [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)] : (Cq X A).Nonempty :=
  OQP34.Controls.multi_cq_nonempty

theorem cq_subset_cqc {n : ℕ} (X A : Fin n → Type*) [∀ i, Fintype (A i)] : Cq X A ⊆ Cqc X A :=
  OQP34.multiFiniteTensorCorrelations_subset X A

theorem cqc_empty {n : ℕ} {X A : Fin n → Type*} [∀ i, Fintype (A i)] (i : Fin n)
    [IsEmpty (A i)] (x : ∀ i, X i) : Cqc X A = ∅ :=
  OQP34.Controls.multi_cqc_empty_of_isEmpty i x

theorem outcomes_needed {n : ℕ} {X A : Fin n → Type*} [∀ i, Fintype (A i)] (i : Fin n)
    [IsEmpty (A i)] (x : ∀ i, X i) :
    Cq X A ⊆ ∅ ∧ ∅ ⊆ Cqc X A ∧ IsSemialgebraicTables (∅ : Set (Table X A)) :=
  ⟨(cq_subset_cqc X A).trans (cqc_empty i x).subset, Set.empty_subset _, empty_semialgebraic X A⟩

theorem settings_needed {n : ℕ} {X A : Fin n → Type*} (i : Fin n) [IsEmpty (X i)]
    (C : Set (Table X A)) : IsSemialgebraicTables C := by
  have : IsEmpty ((i : Fin n) → X i) := ⟨fun x => isEmptyElim (x i)⟩
  rcases C.eq_empty_or_nonempty with rfl | h
  · exact empty_semialgebraic X A
  · rw [Subsingleton.eq_univ_of_nonempty h]
    exact univ_semialgebraic X A

end QuantumCorrelations.Control

/-- info: 'QuantumCorrelations.Control.univ_semialgebraic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms QuantumCorrelations.Control.univ_semialgebraic

/-- info: 'QuantumCorrelations.Control.empty_semialgebraic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms QuantumCorrelations.Control.empty_semialgebraic

/-- info: 'QuantumCorrelations.Control.singleton_semialgebraic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms QuantumCorrelations.Control.singleton_semialgebraic

/-- info: 'QuantumCorrelations.Control.cq_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms QuantumCorrelations.Control.cq_nonempty

/-- info: 'QuantumCorrelations.Control.cq_subset_cqc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms QuantumCorrelations.Control.cq_subset_cqc

/-- info: 'QuantumCorrelations.Control.cqc_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms QuantumCorrelations.Control.cqc_empty

/-- info: 'QuantumCorrelations.Control.outcomes_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms QuantumCorrelations.Control.outcomes_needed

/-- info: 'QuantumCorrelations.Control.settings_needed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms QuantumCorrelations.Control.settings_needed
