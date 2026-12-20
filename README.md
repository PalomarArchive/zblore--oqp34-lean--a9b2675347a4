# Quantum correlations with 3 settings and 3 outcomes are not semialgebraic, in Lean

**Open Quantum Problem 34, "Algebraic nature of quantum nonlocality"** ([IQOQI Vienna, Open Quantum Problems](https://oqp.iqoqi.oeaw.ac.at/the-geometry-of-quantum-nonlocality/)), is about Bell experiments. Several parties share a quantum state. Each party chooses one of a number of measurements (its setting) and gets an outcome. The experiment is described by the table of all joint probabilities `p(a, b | x, y)`. For a fixed number of parties, settings and outcomes, the problem asks whether the closure of the set of quantum tables is semialgebraic, which means that finitely many real polynomial equalities and inequalities describe it.

The answer was already known to be no. M. Gao, Z. Ji and C. Liu ([arXiv:2609.18865](https://arxiv.org/abs/2609.18865), a preprint of September 2026) prove it for two parties with four settings and two outcomes each. This repository proves it for a different case, three settings and three outcomes, which their results do not reach.

> **Theorem A.** Take two parties with 3 settings and 3 outcomes each. No set `C` of tables with `C_q ⊆ C ⊆ C_qc` is semialgebraic.
>
> **Theorem B.** Take any number of parties, at least two, where two of them have at least 3 settings and at least 3 outcomes each. The other parties may have any nonempty finite sets of settings and outcomes. Again no set `C` with `C_q ⊆ C ⊆ C_qc` is semialgebraic.

`C_q` is the set of tables that come from finite-dimensional tensor-product strategies. `C_qc` is the set that comes from commuting-operator strategies. The closure of `C_q` is called `C_qa`. It is the set the problem asks about, by a standard identification explained below, and the repository proves that it is not semialgebraic in any of these scenarios. The proof has no `sorry` and uses only Lean's three standard axioms.

## What was known

- **Two settings with two outcomes:** the answer is yes. The problem page credits Tsirelson for two parties and Ll. Masanes ([arXiv:quant-ph/0512100](https://arxiv.org/abs/quant-ph/0512100)) for any number of parties.
- **Two parties with at least 4 settings and at least 2 outcomes each:** the answer is no, by Gao, Ji and Liu (Corollary S16). Their Corollary S8 covers every set between `C_q` and `C_qc` for four settings and two outcomes.
- **An earlier expectation:** N. Ozawa ([arXiv:1212.1700](https://arxiv.org/abs/1212.1700), Section 20) wrote that two-party sets of this kind are very likely not semialgebraic, apart from the case of two settings with two outcomes. He gave no proof.

So for two parties, the cases here that their theorem does not cover are those where each party has at least 3 settings and 3 outcomes and at least one party has exactly 3 settings. Adding more parties is an elementary step, and the same step would extend their theorem.

**As far as I could find, the case of 3 settings and 3 outcomes is new.** The searches and their limits are under "Related work". Nobody working in this field has checked that yet.

## The statements

`Challenge.lean` states the results on their own, with every definition written out from Mathlib, and `Solution.lean` proves them. It has four theorems, in the namespace `QuantumCorrelations`:

| | Every `C` with `C_q ⊆ C ⊆ C_qc` | `C_qa` |
|---|---|---|
| Theorem A | `theorem_A` | `theorem_A_closure` |
| Theorem B | `theorem_B` | `theorem_B_closure` |

The library in `OQP34/` proves them in this form:

```lean
theorem not_isSemialgebraic_of_cq_subset_of_subset_cqc
    (C : Set (BipartiteCorrelation Setting Setting Outcome Outcome))
    (hq : FiniteTensorCorrelations Setting Setting Outcome Outcome ⊆ C)
    (hqc : C ⊆ CommutingOperatorCorrelations Setting Setting Outcome Outcome) :
    ¬IsSemialgebraicBehaviorSet C

theorem not_isSemialgebraic_multi_pair {m : ℕ} {X A : Fin (m + 2) → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (X i)] [∀ i, Nonempty (A i)]
    {i j : Fin (m + 2)} (hij : i ≠ j)
    (hXi : 3 ≤ Fintype.card (X i)) (hXj : 3 ≤ Fintype.card (X j))
    (hAi : 3 ≤ Fintype.card (A i)) (hAj : 3 ≤ Fintype.card (A j))
    (C : Set (MultiCorrelation X A)) (hq : MultiFiniteTensorCorrelations X A ⊆ C)
    (hqc : C ⊆ MultiCommutingOperatorCorrelations X A) :
    ¬IsSemialgebraicMultiSet C
```

The first is Theorem A, where `Setting` and `Outcome` are both `Fin 3`. The second is Theorem B, where party `i` has settings `X i` and outcomes `A i`. The library's results are in the namespace `OQP34`:

| Scenario | Every `C` with `C_q ⊆ C ⊆ C_qc` | `C_q` | `C_qc` | `C_qa` |
|---|---|---|---|---|
| Two parties, 3 settings, 3 outcomes | `not_isSemialgebraic_of_cq_subset_of_subset_cqc` | `not_isSemialgebraic_cq` | `not_isSemialgebraic_cqc` | `not_isSemialgebraic_cqa` |
| Two parties, at least 3 settings and 3 outcomes each | `not_isSemialgebraic_of_three_le` | | | `not_isSemialgebraic_cqa_of_three_le` |
| Any number of parties, parties 0 and 1 large | `not_isSemialgebraic_multi` | `not_isSemialgebraic_multi_cq` | `not_isSemialgebraic_multi_cqc` | `not_isSemialgebraic_multi_cqa` |
| Any number of parties, any two of them large | `not_isSemialgebraic_multi_pair` | `not_isSemialgebraic_multi_pair_cq` | `not_isSemialgebraic_multi_pair_cqc` | `not_isSemialgebraic_multi_pair_cqa` |

"Large" means at least 3 settings and at least 3 outcomes. `not_isSemialgebraic_multi_of_subset_cqa` is one more version, for every `C` with `C_q ⊆ C ⊆ C_qa` when parties 0 and 1 are large. The results about `C_qa` in the last three rows, and that extra version, take the sets of settings and outcomes in `Type`. This is no restriction for finite sets, which can be relabelled by `Fin k`.

**The definitions.**

- **`C_q`:** each party has a finite-dimensional space `ℂ^d`, with `d` at least 1 and no upper limit. Each setting is a projective measurement on that party's space, and the state is a unit vector in the tensor product. The table is given by the Born rule, for example `p(a, b | x, y) = Re ⟨ξ, E_{x,a} F_{y,b} ξ⟩` for two parties.
- **`C_qc`:** all parties measure one Hilbert space of any dimension. The measurements are projective, operators of different parties commute, and the state is a unit vector.
- **`C_qa`:** the closure of `C_q`.
- **Semialgebraic:** the set of tables, written as vectors in `ℝ^D`, is a finite Boolean combination of sets `{f = 0}` and `{f > 0}` with `f` a real polynomial (TauCeti's `IsSemialgebraic`). The problem page asks for one finite list of polynomial inequalities. That is a special case, so a negative answer here is a negative answer there.

In the library, `C_q`, `C_qa` and `C_qc` for two parties are the definitions of PaperLib, DeepMind's library (`FiniteTensorCorrelations`, `ApproxTensorCorrelations` and `CommutingOperatorCorrelations`), copied into `OQP34/PaperLib/`. PaperLib has no version for more parties, so `OQP34/MoreParties.lean` defines them in the same way. `Challenge.lean` uses that version for two parties as well.

## What this says about Problem 34

The problem is posed for general measurements (POVMs) and density operators, and the Lean uses projective measurements and unit vectors. The two give the same closure by standard arguments: dilate the measurements, purify the state, and if infinite-dimensional tensor products are allowed, approximate the state and the measurements in finite dimensions. (V. I. Paulsen, S. Severini, D. Stahlke, I. G. Todorov and A. Winter, [arXiv:1407.6918](https://arxiv.org/abs/1407.6918), Section 2, discuss the step from general to projective measurements for two parties.) **These arguments are not formalised here.** With them, the results answer Problem 34 in the negative for every scenario in Theorem B.

The theorems about every set `C` depend less on this. The `C_q` used here is contained in the one with general measurements and density operators, so any set that contains the larger `C_q` also contains this one.

## The proof

This is an outline. `PROOF.md` has the full written proof and a table of where the Lean differs from it.

The method is the one of Gao, Ji and Liu. They use four settings with two outcomes and four projections that sum to a multiple of the identity. Here there are three settings with three outcomes, and three operators with eigenvalues in `{0, 1, 2}`.

1. **A test polynomial** (`Witness`). Give the outcomes the values 0, 1 and 2. For a table `p` and a real number `γ` put

   ```
   F(p, γ) = Σ_{x,y,a,b} a b p(a,b|x,y) - 2γ Σ_{x,a,b} a p(a,b|x,0) + γ².
   ```

   Call a table synchronous if equal settings never give different outcomes. Let `Γ(C)` be the set of `γ` for which some synchronous `p` in `C` has `F(p, γ) = 0`. If `C` is semialgebraic then so is `Γ(C)`, by the Tarski-Seidenberg theorem. A semialgebraic subset of the real line is a finite union of points and intervals.

2. **From a zero of `F` to three operators** (`Extraction`). Take a synchronous `p` in `C_qc` with `F(p, γ) = 0`, and let `A_x = E_{x,1} + 2 E_{x,2}` be Alice's operator for setting `x`. Synchrony gives `F(p, γ) = ‖(A_0 + A_1 + A_2 - γ) ξ‖²`, so `A_0 + A_1 + A_2` acts as `γ` on the state `ξ`. It also acts as `γ` on the closed span of the vectors that Bob's projections make from `ξ`. Restricted to that space, the `A_x` are three self-adjoint operators with spectrum in `{0, 1, 2}` whose sum is `γ` times the identity.

3. **`γ` is rational** (`Lagrange`, `Family`, `Coxeter`, `ThreeProjections`, `Rationality`). Suppose `γ` is irrational.
   - If `γ > 3`, replace each `A_x` by `2 - A_x`. The sum becomes `6 - γ`, which is below 3.
   - If `2 < γ < 3`, a construction from reflection and Coxeter functors gives three new operators of the same kind, on another nonzero Hilbert space, with sum `(4γ - 9)/(γ - 2)`. This is again irrational and below 3, and `1/(3 - γ)` has gone down by exactly 1. So after finitely many steps the sum is below 2.
   - If `γ < 2`, no `A_x` can have the eigenvalue 2, so the `A_x` are projections. Three projections on a nonzero space can only sum to a multiple `γ` of the identity when `γ` is 0, 1, 3/2, 2 or 3. These are all rational, which is a contradiction.

   Nothing here needs the space to be finite-dimensional. So `Γ(C_qc)` contains only rational numbers.

4. **`Γ(C_q)` is infinite** (`Ladder`, `Realisation`). Start with `A_0 = A_1 = 1` and `A_2 = 0` on `ℂ`, where the sum is 2. Running the construction the other way takes a sum `y` to `2 + 1/(4 - y)`, so it gives operators on finite-dimensional spaces with sum `3 - 1/m` for `m = 1, 2, 3, …`. Each of these comes from a synchronous table in `C_q`: the two parties share a maximally entangled state, and Bob measures the complex conjugates of Alice's projections.

5. **Theorem A** (`TheoremA`). Suppose `C_q ⊆ C ⊆ C_qc` and `C` is semialgebraic. By step 3, `Γ(C)` contains only rational numbers, so it contains no interval and is finite. By step 4 it is infinite. This is a contradiction.

6. **More settings and outcomes** (`MoreSettings`). Keep three settings for each party and merge the outcomes down to three. This is a linear map on tables, so it takes semialgebraic sets to semialgebraic sets, and it takes `C` to a set between `C_q` and `C_qc` for 3 settings and 3 outcomes.

7. **More parties** (`MoreParties`). Fix the settings of the other parties and sum over their outcomes. This too is linear, and it takes `C` to a set between `C_q` and `C_qc` for two parties. Renaming the parties covers any two large parties, not only the first two.

8. **The closure.** For two parties, PaperLib proves that `C_qa ⊆ C_qc` (copied in `OQP34/PaperLib/ApproxSubsetCommuting.lean`), so Theorem A and step 6 apply to `C_qa`. For more parties, the map in step 7 takes `C_q` into the two-party `C_q`: it splits the state into pieces, one for each basis state of the other parties, and `C_q` is convex. The map is continuous, so it takes `C_qa` into the two-party `C_qa`.

## Checks

- **Axioms.** `audit/Axioms.lean` checks the axioms behind the four theorems of `Challenge.lean`, every theorem in the second table above, the controls in `OQP34/Controls.lean` and the Tarski-Seidenberg theorem. It fails if any of them uses anything but `propext`, `Classical.choice` and `Quot.sound`.
- **Controls** (`OQP34/Controls.lean` and `audit/Control.lean`, which the theorems do not use).
  - With 3 settings and 3 outcomes, the set of all tables, the empty set, every single table and the set of classical tables (mixtures of deterministic ones) are semialgebraic in the sense used here. So the theorems are not true for a trivial reason.
  - For any number of parties, at least two, `C_q` is not empty when every party has a setting and an outcome. `OQP34/MoreParties.lean` proves that it is contained in `C_qc`. So the hypotheses can be met.
  - If some party has no outcomes while every party has a setting, then `C_qc` is empty, so the assumption that every party has an outcome cannot be dropped. If some party has no settings, every set of tables is semialgebraic, so the assumption on settings cannot be dropped either.
  - For two parties, the definitions for any number of parties agree with PaperLib's `C_q` and `C_qc`.

## Not covered

- **General measurements and density operators.** The arguments that connect them to the definitions here are cited and not formalised.
- **Closedness of `C_qc`.** It is not proved here, and only `C_qa ⊆ C_qc` for two parties is needed.
- **3 settings with 2 outcomes, and 2 settings with 3 or more outcomes.** This repository says nothing about them.

## Related work

- **The searches for an earlier proof.** Claude Code searched on 13 December 2026, and again on 20 December for anything new, and GPT-6 Astra ran its own web search on 20 December. Between them they covered arXiv, the papers that Semantic Scholar lists as citing Gao, Ji and Liu, GitHub, the [openquantumproblems.com](https://openquantumproblems.com) catalogue and the Palomar registry. They found no proof for 3 settings and 3 outcomes. The limits: Google Scholar, MathSciNet and zbMATH were not searched, some of the citing papers were read only as abstracts, and a short argument could sit as a remark in a paper on another topic.
- **Lean proofs of the result of Gao, Ji and Liu.** There are two: [Google DeepMind's](https://github.com/google-deepmind/formal-papers-2026/tree/74af66e0efa81b88015ad1a417c9749fe05e2636/arxiv/2609.18865) and [Chenghua Liu's](https://github.com/liuchliuch/nonsemialgebraic-quantum-behaviors-lean). Their results for larger scenarios need at least 4 settings for each party.
- **What comes from DeepMind's.** The definitions of synchronous tables and of semialgebraic sets of tables, and two small lemmas in `ThreeProjections.lean`, are copied or adapted from it. Step 2 follows its argument. `NOTICE` and the files give the details.
- **The operator theory is classical.** S. A. Kruglyak, V. I. Rabanovich and Yu. S. Samoilenko, "On sums of projections", Funct. Anal. Appl. 36 (2002), 182-195, [doi:10.1023/A:1020193804109](https://doi.org/10.1023/A:1020193804109), Proposition 2(a), has the list 0, 1, 3/2, 2, 3 used in step 3. The reflection and Coxeter functors are from the same school. The Lean proves what it needs and does not rely on these papers.

## Files

- `Challenge.lean`, `Solution.lean`: the four theorems, stated and then proved from the library.
- `PROOF.md`: the written proof. The notes in the Lean files refer to its lemma numbers.
- `OQP34/Defs.lean`: settings, outcomes, synchronous tables and semialgebraic sets of tables.
- `OQP34/Triple.lean`: the three operators of step 2.
- `OQP34/Witness.lean`, `Extraction.lean`, `Lagrange.lean`, `Family.lean`, `Coxeter.lean`, `ThreeProjections.lean`, `Rationality.lean`, `Ladder.lean`, `Realisation.lean`: steps 1 to 4.
- `OQP34/TheoremA.lean`, `MoreSettings.lean`, `MoreParties.lean`: steps 5 to 8.
- `OQP34/PaperLib/`: the definitions and proofs copied from PaperLib.
- `OQP34/Controls.lean`, `audit/`: the checks.
- `comparator.json`, `formalization.yaml`, `scripts/`, `.github/workflows/`: the files that the [Palomar registry](https://palomar-registry.org) asks for, and the automatic checks.

## Building

Lean `v4.36.0`, with [TauCeti](https://github.com/TauCetiProject/TauCeti) (commit `d91980b`) and the Mathlib it uses (commit `fc4f59e`). TauCeti supplies semialgebraic sets and the Tarski-Seidenberg theorem. PaperLib is not a dependency: the parts used, about 1,200 lines, are copied into `OQP34/PaperLib/`.

```
lake exe cache get
lake build
lake env lean audit/Axioms.lean
lake env lean -DautoImplicit=false audit/Control.lean
```

The first command fetches Mathlib. The parts of TauCeti that are needed may have to be built from source, which takes a while. The build prints some style warnings. The only warnings about `sorry` are the four in `Challenge.lean`, which states the theorems without proofs so that a checker can compare them with `Solution.lean`. The two audit commands print nothing when they pass.

## How it was made

I asked Claude Code to survey the open problems on the IQOQI list on 12 December 2026, and one of its agents (Claude Opus 5.5) sketched this case. I chose it the next day. The written proof (13 December) and the Lean (16 and 17 December) were done with Claude Code (Claude Opus 5.5). Two AI models, Claude Fable 5.2 in a fresh context and GPT-6 Astra, each reviewed the written proof and then the Lean. The argument in step 3 that works on any Hilbert space came out of Fable's review of the written proof. Astra's review of the Lean, on 20 December, found no error in a statement or a proof. The files were then arranged for the Palomar registry, and Astra reviewed that version the same day with the same result. No person working in this field has checked the proof or the searches yet.

## Licence

Apache 2.0. See `LICENSE` and `NOTICE`.
