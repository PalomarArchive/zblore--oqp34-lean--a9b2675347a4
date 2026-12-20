# The written proof

This is the proof that the Lean follows. The notes in the Lean files refer to its lemma numbers. It is stated for general measurements (POVMs) and density operators, as Open Quantum Problem 34 is; the Lean uses projective measurements and unit vectors. The last section lists where the Lean takes a different route.

**What was known.** Open Quantum Problem 34 (IQOQI Vienna, "Algebraic nature of quantum nonlocality") asks whether the closure of the quantum correlation set is semialgebraic, for every number of parties N, settings M and outcomes K.
- The page attributes the positive answer for M = K = 2 to Tsirelson (two parties) and Masanes (any N).
- Gao, Ji and Liu ([GJL], a preprint) answer no for two parties with four binary settings. Their Corollary S8 covers every set between C_q and C_qc, and their Corollary S16 covers two parties with at least 4 settings and at least 2 outcomes each.

## Statements

All parties have nonempty finite sets of settings and outcomes.

**Theorem A.** Take two parties, each with 3 settings and 3 outcomes. Let C be any set of correlations with C_q ⊆ C ⊆ C_qc. Then C is not semialgebraic. In particular C_q, its closure C_qa, and C_qc are not semialgebraic.

**Theorem B.** Take N ≥ 2 parties, at least two of which each have at least 3 settings and at least 3 outcomes. The other parties may have any (nonempty) numbers of settings and outcomes, and the numbers may differ between parties. Then every set C with C_q ⊆ C ⊆ C_qc is not semialgebraic.

**Consequence for OQP 34.** The answer is no for every scenario in which two parties each have at least 3 settings and 3 outcomes.

The same argument (Lemmas 9 and 10) carries Gao-Ji-Liu's result to every scenario in which two parties each have at least 4 settings and 2 outcomes. That extension is an elementary consequence of their bipartite theorem and is not claimed as new.

**Uniform scenarios** (every party with M settings and K outcomes, N ≥ 2):
- the cases M = 1 and K = 1 are trivial;
- M = K = 2 is positive, by Tsirelson and Masanes;
- M ≥ 3 with K ≥ 3, and M ≥ 4 with K ≥ 2, are negative.

That leaves M = 3 with K = 2, and M = 2 with K ≥ 3. These are not settled by the results cited here.

**Mixed scenarios.** The two threshold conditions above are sufficient conditions for a negative answer. The remaining mixed scenarios are not classified here, and some of them are trivially positive. For example, (1 setting, 3 outcomes) against (3 settings, 2 outcomes) is a local polytope, because every no-signalling correlation there is local. In particular, this argument does not settle (3 settings, 3 outcomes) against (3 settings, 2 outcomes).

## Definitions and standard facts

**Scenario.** A scenario has N parties. Party j has settings x_j in a nonempty finite set X_j and outcomes a_j in a nonempty finite set A_j. A correlation is a vector p = (p(a|x)) in R^D, where a = (a_1, ..., a_N), x = (x_1, ..., x_N) and D = Π_j |X_j||A_j|.

**The three sets of correlations.**
- **C_q:** there are finite-dimensional Hilbert spaces H_1, ..., H_N, a density operator ρ on their tensor product, and a POVM (E^j_{x,a})_a on H_j for each party j and setting x, such that p(a|x) = tr(ρ E^1_{x_1,a_1} ⊗ ... ⊗ E^N_{x_N,a_N}).
- **C_qa:** the closure of C_q in R^D.
- **C_qc:** there are a Hilbert space H, a unit vector ψ, and projection-valued measures (P^j_{x,a})_a on H, with operators of different parties commuting, such that p(a|x) = ⟨ψ, P^1_{x_1,a_1} ... P^N_{x_N,a_N} ψ⟩.

**How these relate to OQP 34.** The closure asked about in OQP 34 is C_qa. Allowing infinite-dimensional tensor-product realisations gives the same closure: compress a normal state and the local POVMs to finite-rank local projections that capture almost all of the state's mass. So no identification of the unclosed sets is needed.

**Standard facts.**
- Dilation of finitely many POVMs to PVMs on a common finite-dimensional space, and purification of ρ on an ancilla held by one party, give C_q ⊆ C_qc.
- C_qc is closed, so C_qa ⊆ C_qc.

**Semialgebraic sets.**
- A subset of R^D is semialgebraic if it is a finite Boolean combination of sets {f > 0} and {f = 0}, with f a real polynomial.
- Intersections and preimages under polynomial maps are semialgebraic.
- **Tarski-Seidenberg:** the image of a semialgebraic set under a linear map is semialgebraic.
- A semialgebraic subset of R is a finite union of points and open intervals.

**Synchronous correlations.** In the bipartite scenario with X_A = X_B = X and A_A = A_B = A, a correlation is synchronous if p(a,b|x,x) = 0 whenever a ≠ b. These are linear equations.

**Lemma 1** (Paulsen, Severini, Stahlke, Todorov and Winter [PSSTW], Theorem 5.5 and Corollary 5.6). Let p be a synchronous correlation in C_qc. Then there are:
- a unital C*-algebra 𝒜 with a tracial state τ;
- projections e_{x,a} in 𝒜 with Σ_a e_{x,a} = 1 for each x;

such that p(a,b|x,y) = τ(e_{x,a} e_{y,b}). Only this direction is used.

## The test polynomial

From here on, X = {1,2,3} and A = {0,1,2}. For every p in R^D and every real γ, set

F(p, γ) = Σ_{x,y,a,b} a b p(a,b|x,y) - 2γ Σ_{x,a} a p_A(a|x) + γ², with p_A(a|x) = Σ_b p(a,b|x,1).

F is a polynomial on all of R^D × R. Taking Bob's setting 1 in p_A is a convention: it makes F a polynomial without appealing to no-signalling.

**Lemma 2.** If p(a,b|x,y) = τ(e_{x,a} e_{y,b}) as in Lemma 1, put A_x = e_{x,1} + 2 e_{x,2} and T = A_1 + A_2 + A_3. Then F(p, γ) = τ((T - γ)²).

*Proof.*
- Σ_{x,y,a,b} a b τ(e_{x,a} e_{y,b}) = Σ_{x,y} τ(A_x A_y) = τ(T²).
- Σ_b τ(e_{x,a} e_{1,b}) = τ(e_{x,a}), so the middle term is -2γ τ(T).
- With τ(1) = 1, F = τ(T²) - 2γ τ(T) + γ² = τ((T - γ)²). ∎

For a set C of correlations, define

Γ(C) = {γ in R : some synchronous p in C has F(p, γ) = 0}.

Γ is monotone: C ⊆ C' implies Γ(C) ⊆ Γ(C').

**Lemma 3.** If C is semialgebraic, so is Γ(C).

*Proof.* The set of pairs (p, γ) with p in C, p synchronous and F(p, γ) = 0 is semialgebraic. Γ(C) is its image under the linear map (p, γ) ↦ γ, so Tarski-Seidenberg applies. ∎

## Two functors

These are the classical reflection functors of the Kiev school ([KRS], [O], [OS]), written out for this case.

**Families.** Let H be any nonzero Hilbert space, of any dimension. Consider self-adjoint A_1, A_2, A_3 ≥ 0 on H with Σ A_x = γ I, where each A_x has spectrum in {0, a_x, b_x} with 0 < a_x < b_x. Not every listed value has to occur. Call this a family with pairs (a_x, b_x) and sum γ. A family with every pair equal to (1, 2) is a **γ-triple**.

**Functor T.** Replace each A_x by b_x I - A_x. The result is a family on the same space, with pairs (b_x - a_x, b_x) and sum Σ b_x - γ.

**Functor S.** Assume γ > b_x for every x.
- **Setup.** Let R_x = Ran A_x, which is closed because A_x has finite spectrum. Let J_x = A_x^{1/2}, and define W : H → ⊕_x R_x by W h = (J_x h)_x. Then W* W = Σ A_x = γ I, so W/√γ is an isometry and W W*/γ is the projection onto Ran W.
- **The new space.** Let P' = I - W W*/γ, the projection onto H' = (Ran W)^⊥ ⊆ ⊕_x R_x. Let Π_x be the coordinate projection onto the summand R_x, and define B_x = γ P' Π_x P', restricted to H'.
- **The sum.** Σ_x B_x = γ P' = γ I_{H'}.
- **The spectra.**
  - For bounded X and Y, XY and YX have the same nonzero spectrum. Take X = P' Π_x and Y = Π_x P': then P' Π_x P' and Π_x P' Π_x have the same nonzero spectrum.
  - Π_x W W* Π_x acts on R_x as J_x J_x = A_x. So Π_x P' Π_x acts on R_x as I - A_x/γ, and as 0 on the other summands.
  - On R_x, I - A_x/γ has spectrum in {1 - a_x/γ, 1 - b_x/γ}, both positive.
  - Hence B_x has spectrum in {0, γ - b_x, γ - a_x}, where 0 < γ - b_x < γ - a_x.
- **H' is nonzero.** Suppose H' = 0. Then W W* = γ I on ⊕ R_x, so for u in R_x, A_x u = J_x J_x u = γ u. But A_x has no eigenvalue γ (γ > b_x). So every R_x = 0, which contradicts Σ A_x = γ I with γ > 0.

The output is a family on H' with pairs (γ - b_x, γ - a_x) and sum γ. In finite dimension, dim H' = Σ_x rank A_x - dim H.

**The step g (forward).** Start from a γ-triple with γ = y < 4, and put c = 1/(4 - y). Apply in turn: rescale by c, T, S, T, S. The pair is the same on all three arms:

| Step | Pair (a, b) | Sum | Condition for S |
|---|---|---|---|
| rescale | (c, 2c) | c y | |
| T | (c, 2c) | c (6 - y) | |
| S | (1, c (5 - y)) | c (6 - y) | c (6 - y) > 2c, i.e. y < 4 |
| T | (c, c (5 - y)) | c (9 - 2y) | |
| S | (1, 2) | c (9 - 2y) | c (9 - 2y) > c (5 - y), i.e. y < 4 |

The result is a γ-triple with sum 2 + 1/(4 - y). For y ≠ 3, writing ε = 3 - γ, the step sends 1/ε to 1/ε + 1. At y = 3 the step is valid and fixes the sum.

**The step g⁻¹ (backward).** Start from a γ-triple with sum y > 2. Apply S, T, S, T, then rescale by 1/(y - 2):

| Step | Pair (a, b) | Sum | Condition |
|---|---|---|---|
| S | (y - 2, y - 1) | y | y > 2 |
| T | (1, y - 1) | 2y - 3 | 1 < y - 1, i.e. y > 2 |
| S | (y - 2, 2y - 4) | 2y - 3 | 2y - 3 > y - 1, i.e. y > 2 |
| T | (y - 2, 2y - 4) | 4y - 9 | |
| rescale | (1, 2) | (4y - 9)/(y - 2) | |

The result is a γ-triple on a nonzero space with sum (4y - 9)/(y - 2). For y ≠ 3, 1/ε goes to 1/ε - 1.

## Upper side: Γ(C_qc) consists of rational numbers

**Lemma 4 (three projections; [KRS], Proposition 2(a)).** Let P_1, P_2, P_3 be projections on a nonzero Hilbert space with P_1 + P_2 + P_3 = γ I. Then γ is in {0, 1, 3/2, 2, 3}.

*Proof.* Put S = P_1 + P_2 and D = P_1 - P_2.
- Since γ - S = P_3 is a projection, σ(S) ⊆ {γ - 1, γ}.
- Expanding gives DS + SD = 2D, that is, D(S - 1) + (S - 1)D = 0.

**Case: ker D ≠ 0.**
- If Dv = 0, then D(S - 1)v = -(S - 1)Dv = 0, so ker D is invariant under S. Since S is self-adjoint, ker D is reducing.
- On ker D we have P_1 v = P_2 v, so S v = 2 P_1 v. Hence ker D is invariant under P_1, and P_1 restricted to it is a projection.
- So the spectrum of S on ker D is a nonempty subset of {0, 2}, and also of {γ - 1, γ}. Hence γ is in {0, 1, 2, 3}.

**Case: ker D = 0.**
- H is the orthogonal sum of the eigenspaces of S - 1, for eigenvalues in {γ - 2, γ - 1}.
- Let v be an eigenvector of S - 1 for an eigenvalue λ. Then Dv ≠ 0 and (S - 1)Dv = -λ Dv, so -λ is also an eigenvalue.
- So the nonempty set σ(S - 1) ⊆ {γ - 2, γ - 1} is symmetric about 0.
- Either σ(S - 1) = {0}, giving γ = 1 or γ = 2; or γ - 2 = -(γ - 1), giving γ = 3/2. ∎

**Lemma 5.** If a γ-triple exists on a nonzero Hilbert space, then γ is rational.

*Proof.* Suppose γ is irrational.
- **Range of γ.** Since 0 ≤ A_x ≤ 2, we have 0 ≤ γ ≤ 6. Irrationality excludes 0, 3 and 6.
- **Reduce to γ < 3.** If γ > 3, apply T: the operators 2 - A_x form a γ-triple with sum 6 - γ in (0, 3), still irrational.
- **Run g backwards.** Put t = 1/(3 - γ), which is positive and irrational. While t > 1 (that is, γ > 2), apply g⁻¹. Each application lowers t by 1, keeps it irrational, and keeps the space nonzero.
- **Stop.** After finitely many steps t lies in (0, 1), so the sum γ_0 satisfies γ_0 < 2.
  - Positivity gives γ_0 ≥ 0, and irrationality gives γ_0 > 0.
  - If the formal value were negative, that alone would contradict existence.
- **Three projections.** For each x, A_x ≤ Σ A_y = γ_0 I < 2I, so A_x has no eigenvalue 2. Thus each A_x is a projection, and the A_x are three projections summing to γ_0 I.
- **Contradiction.** By Lemma 4, γ_0 is rational. ∎

The rationality of γ is also classical: [MRS], Theorem 3, lists all admissible γ for this problem. Another route uses finite-dimensionality of irreducible families ([O], Theorem 3), the C*-algebra generated by a triple, and a trace. The proof above needs neither.

**Lemma 6.** Γ(C_qc) ⊆ Q.

*Proof.* Let γ be in Γ(C_qc). Take a synchronous p in C_qc with F(p, γ) = 0, and represent it as in Lemma 1. By Lemma 2, τ(X²) = 0, where X = T - γ is self-adjoint.
1. **T acts as γ on the GNS space.** Let (π, H_τ, ξ) be the GNS representation of τ; H_τ ≠ 0 because τ(1) = 1. For b in 𝒜, the trace property and b b* ≤ ‖b‖² give ‖π(X) π(b) ξ‖² = τ(b* X² b) = τ(X b b* X) ≤ ‖b‖² τ(X²) = 0. So π(X) vanishes on the dense subspace π(𝒜)ξ, hence π(X) = 0.
2. **A γ-triple.** In each setting x the projections e_{x,a} sum to 1, so they are mutually orthogonal. Hence B_x = π(A_x) is self-adjoint with spectrum in {0, 1, 2}. By step 1, B_1 + B_2 + B_3 = γ I on H_τ ≠ 0, so the B_x form a γ-triple.
3. **Rationality.** By Lemma 5, γ is rational. ∎

## Lower side: Γ(C_q) is infinite

**Lemma 7.** Let n ≥ 1, and let P_{x,a} (x = 1,2,3; a = 0,1,2) be projections on C^n with Σ_a P_{x,a} = I for each x and Σ_x (P_{x,1} + 2 P_{x,2}) = γ I. Then γ is in Γ(C_q).

*Proof.*
- Take Φ = n^{-1/2} Σ_i e_i ⊗ e_i. Alice measures (P_{x,a}); Bob measures the transposes (P_{y,b}^T), which are again PVMs.
- Then p(a,b|x,y) = ⟨Φ, P_{x,a} ⊗ P_{y,b}^T Φ⟩ = (1/n) tr(P_{x,a} P_{y,b}), so p is in C_q.
- p is synchronous, because P_{x,a} P_{x,b} = 0 for a ≠ b.
- Lemma 2 with the trace (1/n) tr gives F(p, γ) = (1/n) tr((Σ_x A_x - γ)²) = 0. ∎

The spectral projections of a γ-triple on C^n give such P_{x,a}.

**Lemma 8.** For every integer m ≥ 1 there is a γ-triple on C^m with γ = 3 - 1/m. The multiplicities of the eigenvalues (0, 1, 2) on arms 1, 2, 3 are:

| m | Arm 1 | Arm 2 | Arm 3 |
|---|---|---|---|
| 3k + 1 | (k, k+1, k) | (k, k+1, k) | (k+1, k, k) |
| 3k + 2 | (k+1, k+1, k) | (k+1, k+1, k) | (k, k+1, k+1) |
| 3k + 3 | (k+1, k+1, k+1) | (k+1, k+1, k+1) | (k+1, k+2, k) |

*Proof.*
- **Seed.** On C^1, A_1 = A_2 = 1 and A_3 = 0 give γ = 2 = 3 - 1/1, with multiplicities (0,1,0), (0,1,0), (1,0,0).
- **Existence.** If γ = 3 - 1/m, then γ < 4, and the forward step g gives a γ-triple on a nonzero finite-dimensional space with sum 2 + 1/(1 + 1/m) = 3 - 1/(m+1).
- **Dimension and multiplicities.**
  - On an n-dimensional input with sum y, write (u_x, v_x, w_x) for the multiplicities of (0, 1, 2) on arm x, and U, V, W for their totals over the arms. Then U + V + W = 3n and V + 2W = y n.
  - Rescaling changes nothing. After the first T, arm x has rank u_x + v_x = n - w_x, so the first S gives dimension n_1 = 2n - W, with multiplicities (n - W + w_x, u_x, v_x).
  - The second T gives (v_x, u_x, n - W + w_x). The second S gives dimension n_2 = Σ_x (u_x + n - W + w_x) - n_1 = n + U - W = (4 - y) n.
  - So one step g maps (u_x, v_x, w_x) to (U - n + v_x, n - W + w_x, u_x) and n to (4 - y) n.
  - For n = m and y = 3 - 1/m this gives dimension m + 1. Substituting each residue class of m modulo 3 proves the table by induction from the seed. ∎

The mirror values 3 + 1/m also lie in Γ(C_q), via A_x ↦ 2 - A_x. They are not needed.

## Proof of Theorem A

Let C_q ⊆ C ⊆ C_qc and suppose C is semialgebraic.
- By Lemma 3, Γ(C) is a finite union of points and open intervals.
- By monotonicity and Lemma 6, Γ(C) ⊆ Γ(C_qc) ⊆ Q. A nonempty open interval contains irrationals, so Γ(C) is finite.
- But by Lemmas 7 and 8, Γ(C) ⊇ Γ(C_q) ⊇ {3 - 1/m : m ≥ 1}, which is infinite. Contradiction. ∎

## Proof of Theorem B

**Lemma 9 (more settings and outcomes).** Let S be the bipartite scenario with 3 settings and 3 outcomes per party, and S' a bipartite scenario in which each party has at least 3 settings and at least 3 outcomes. There are linear maps ι : R^{D(S)} → R^{D(S')} and ρ : R^{D(S')} → R^{D(S)} with ρ∘ι = id, ι(C_t(S)) ⊆ C_t(S') and ρ(C_t(S')) ⊆ C_t(S) for t in {q, qa, qc}.

*Proof.*
- **ι.** Each extra setting of a party repeats that party's setting 1, and extra outcomes get probability 0. Strategies extend accordingly: repeat the measurement and add zero effects.
- **ρ.** Keep settings 1 to 3, and merge every outcome other than 0 and 1 into outcome 2. Merging coarse-grains each measurement.
- **The case qa.** It follows from q, because ι and ρ are continuous. ∎

**Lemma 10 (more parties).** Let S be a bipartite scenario and S'' add parties 3, ..., N, with any nonempty sets of settings and outcomes. Call one outcome of each extra party 0. There are linear maps ι, ρ with the same properties as in Lemma 9.

*Proof.*
- **ι.** Set ι(p)(a, c|x, z) = p(a|x) Π_{j ≥ 3} δ_{c_j, 0}. The extra parties always answer 0: in the q model they hold a one-dimensional space, and in the qc model their projection for outcome 0 is I.
- **ρ.** Fix one setting z_j for each party j ≥ 3, and set ρ(p)(a|x) = Σ_c p(a, c|x, z). This is linear.
  - For qc, the same vector and the first two parties' projections realise ρ(p), because the extra parties' projections sum to 1.
  - For q, use the reduced state on H_1 ⊗ H_2.
  - For qa, use continuity of ι and ρ.
- **ρ∘ι = id** because the extra parties answer 0 with certainty. ∎

*Proof of Theorem B.*
- **Reduce to Theorem A.** Let C_q(S'') ⊆ C ⊆ C_qc(S''). Order the parties so that parties 1 and 2 each have at least 3 settings and 3 outcomes. Compose the ρ maps of Lemma 10 (S'' to the first two parties) and Lemma 9 (to 3 settings and 3 outcomes). The composite ρ is linear, and so is the composite ι in the other direction.
- **The image is intermediate.**
  - Since ρ(C_qc) ⊆ C_qc, we have ρ(C) ⊆ C_qc(S).
  - Since ρ(ι(C_q(S))) = C_q(S) and ι(C_q(S)) ⊆ C_q(S'') ⊆ C, we have C_q(S) ⊆ ρ(C).
  - So C_q(S) ⊆ ρ(C) ⊆ C_qc(S).
- **Conclude.** If C were semialgebraic, then so would ρ(C) be, by Tarski-Seidenberg. This contradicts Theorem A. ∎

## Sources

- The only specialised theorem about correlation sets that is used is Lemma 1, from [PSSTW]. The rest is standard operator theory (GNS, spectral theory, the nonzero spectrum of XY and YX, dilation, closedness of C_qc) and standard real algebraic geometry (Tarski-Seidenberg).
- The functors T and S, the three-projection fact (Lemma 4) and the list of admissible γ, which includes 3 - 1/m, are classical representation theory of the Kiev school: [KRS], [MRS], [O], [OS].
- The method follows [GJL]. They use four binary settings and sums of four projections, where this proof uses three ternary settings.
- Ozawa ([Oz], Section 20) expressed the expectation that the two-party sets are not semialgebraic except in the case of two settings with two outcomes, and gave no proof.

## Where the test stops

It does not reach the uniform cases left open above.
- For 3 binary settings, Lemma 4 allows only finitely many γ.
- For 2 settings with fixed spectra E_1 and E_2, A_1 + A_2 = γ I forces γ into the finite set E_1 + E_2.

This shows only that this family of tests gives finitely many γ there. It is not evidence either way about whether those sets are semialgebraic.

## Where the Lean differs

| Here | Lean |
|---|---|
| C_q with POVMs and density operators | projective measurements and unit vectors; the passage between the two is not formalised |
| Settings and parties numbered from 1 | numbered from 0 |
| Lemmas 1, 2 and 6, by a tracial state and its GNS representation | `Extraction.lean`: restrict to the closed span of the vectors that Bob's projections make from the state; no tracial state is used |
| Lemma 3 | `Witness.lean`, proving only what is needed: Γ(C) is a finite union of points and open intervals |
| Lemma 4 | `ThreeProjections.lean`, by the spectrum of a sum of two projections |
| Functors T and S, the step g and its inverse | `Lagrange.lean`, `Family.lean`, `Coxeter.lean`, `Ladder.lean`, `Rationality.lean`; S is built inside three copies of the space rather than inside the sum of the ranges |
| Lemma 7 | `Realisation.lean` |
| Lemma 8 | `Ladder.lean`, existence only: not the dimension m or the table of multiplicities |
| C_qc is closed, so C_qa ⊆ C_qc | closedness is not proved; for two parties C_qa ⊆ C_qc is proved directly (`PaperLib/ApproxSubsetCommuting.lean`), and for more parties C_qa is mapped into the two-party C_qa |
| Lemmas 9 and 10, with maps ι and ρ | `MoreSettings.lean` and `MoreParties.lean`: the map ρ, and that every table in the smaller C_q is the image of one in the larger C_q |

## References
- **[PSSTW]** V. I. Paulsen, S. Severini, D. Stahlke, I. G. Todorov, A. Winter, "Estimating quantum chromatic numbers", J. Funct. Anal. 270(6) (2016) 2188-2222, doi:10.1016/j.jfa.2016.01.010; arXiv:1407.6918, Theorem 5.5 and Corollary 5.6.
- **[GJL]** M. Gao, Z. Ji, C. Liu, "Quantum Behaviors Are Not Semialgebraic", arXiv:2609.18865 v1 (16 Sep 2026), Corollaries S8, S15, S16.
- **[Oz]** N. Ozawa, "About the Connes embedding conjecture: algebraic approaches", Jpn. J. Math. 8 (2013) 147-183; arXiv:1212.1700 v3, Section 20.
- **[KRS]** S. A. Kruglyak, V. I. Rabanovich, Yu. S. Samoilenko, "On sums of projections", Funktsional. Anal. i Prilozhen. 36(3) (2002) 20-35; Funct. Anal. Appl. 36(3) (2002) 182-195, doi:10.1023/A:1020193804109; Proposition 2(a).
- **[MRS]** A. Mellit, V. Rabanovich, Yu. Samoilenko, "When is a sum of partial reflections equal to a scalar operator?", Funct. Anal. Appl. 38(2) (2004) 157-160 (Russian original pp. 91-94), Theorem 3.
- **[O]** V. Ostrovskyi, arXiv:math/0506505 (2005), Theorem 3: finite-dimensionality of irreducible families for extended Dynkin graphs.
- **[OS]** V. L. Ostrovs'kyj, Yu. S. Samoilenko, "On spectral theorems for families of linearly connected self-adjoint operators with given spectra associated with extended Dynkin graphs", Ukr. Math. J. 58(11) (2006) 1768-1785 (Ukr. Mat. Zh. 1556-1570), doi:10.1007/s11253-006-0167-5. Attribution only.
- **[Ma]** Ll. Masanes, arXiv:quant-ph/0512100: the positive case of two dichotomic observables per site, for any N.
- **OQP 34:** https://oqp.iqoqi.oeaw.ac.at/the-geometry-of-quantum-nonlocality/
