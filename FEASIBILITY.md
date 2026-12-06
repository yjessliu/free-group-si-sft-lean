# Feasibility: free-group SI SFT periodic points (Lean 4 + Mathlib)

Entry: `open-problems-ai-round-1/entries/free-group-si-sft-periodic-points/entry.tex`, Theorem 1.
Toolchain `leanprover/lean4:v4.37.0-rc1`, Mathlib `v4.37.0-rc1` (shared compiled copy, symlinked).

## Exact formal statement (`FreeSFT/Statement.lean`)

```
theorem periodic_dense_cylinder (hB : BrouwerFixedPoint) {n : ℕ} {A : Type*} [Finite A]
    (X : Set (FG n → A)) (hX : IsSFT X) (hSI : IsStronglyIrreducible X) :
    ∀ x ∈ X, ∀ F : Finset (FG n), ∃ y ∈ X, IsPeriodic y ∧ ∀ g ∈ F, y g = x g

theorem main (hB : BrouwerFixedPoint) {n : ℕ} {A : Type*} [Finite A]
    [TopologicalSpace A] [DiscreteTopology A]
    (X : Set (FG n → A)) (hX : IsSFT X) (hSI : IsStronglyIrreducible X) :
    X ⊆ closure {y | y ∈ X ∧ IsPeriodic y}
```

Definitions (all in `Statement.lean`): `FG n = FreeGroup (Fin n)`; `wordDist g h = norm (g⁻¹*h)`
(Mathlib's `FreeGroup.norm` = length of the reduced word); `shift g x = fun h => x (g⁻¹*h)`;
`IsSFT` = finite window `D`, arbitrary forbidden set `P` of patterns on `D`; `IsStronglyIrreducible`
= ∃ R, gluing for finite `U, V` at word distance ≥ R; `IsPeriodic x` = some finite-index subgroup
fixes `x` (the entry's definition: stabilizer of finite index).

Deviations from the entry, each making the formal theorem stronger: no nonemptiness hypothesis;
`n = 0` allowed; SI only for finite `U, V` (the entry: "We only use finite U, V").

## What is assumed

Only Brouwer's fixed-point theorem, as the explicit hypothesis

```
def BrouwerFixedPoint : Prop :=
  ∀ (d : ℕ) (K : Set (Fin d → ℝ)), IsCompact K → Convex ℝ K → K.Nonempty →
    ∀ f, ContinuousOn f K → Set.MapsTo f K K → ∃ p ∈ K, f p = p
```

Mathlib search (pinned rev): `grep -rli brouwer` over Mathlib finds only order-theoretic
"Brouwer" (Heyting/Brouwerian algebras); no Schauder/Kakutani/Sperner/no-retraction fixed-point
theorem; `IsFixedPt` in topology files is only contraction mapping / intermediate value / generic
facts. So Brouwer is genuinely absent and is assumed.

Why this form and not the simplex form: the self-map used (the softened message map Φ^ε) lives on
`C_M = {y ∈ (Δ_A)^S : y_t(a) ≤ M y_t(a')}`, a compact convex polytope that is not a simplex; on the
closed product of simplices the normaliser of Φ^ε can vanish (for n ≥ 2, point masses on different
letters in two directions make `∑_b ∏_{t'} y_{t'}(b) = 0`), so the map does not extend to the full
product of simplices. The statement used is the classical compact-convex form on `ℝ^d`. It is a
true theorem (so `main` is not vacuous). Messages, indexed by `S × A`, are transported to
`Fin d → ℝ` inside the proof.

## Proof plan (everything else proved)

1. **Recoding (Lemma 4).** For `r ≥ 1` covering the window `D` and the target finite set,
   alphabet `A_r = {x|B_r : x ∈ X}` (a finite subtype), relations `E_i` for generators.
   Proved: `y ∈ Y_r ⇒ (g ↦ y_g(1)) ∈ X` (chaining along reduced words), SI transfers with
   constant `R + 2r` (via `norm_mul_le`), every letter occurs, stabilizers carry over.
   Finite balls via `toWord` injecting into bounded-length lists.
2. **Tree facts.** Parent `= mk (toWord g).dropLast`; every Cayley edge is parent–child
   (`toWord_mul_mk_eq`); fact (i) rows/columns nonempty; fact (ii) a legal pattern on a
   parent-closed set containing `1` extends to a point (recursion on `norm`).
3. **Bowen's weight lemma (Lemma 6, Bowen 2009 Lemma 2.3) — proved, not cited.**
   (a) real weight ⇒ rational weight with the same zero pattern: take the ℚ-span of the finitely
   many real weight values, a ℚ-basis, express values in it (the integer linear identities hold
   coefficientwise by linear independence), and replace basis vectors by nearby rationals;
   (b) clear denominators to ℕ; (c) `K = Σ a, Fin (W a)`, permutations `π_i` built from
   `Fintype.equivOfCardEq` on fibres; `FreeGroup.lift` gives the action; the point is the colouring
   of the orbit of `k0`; the stabilizer of `k0` is a finite-index subgroup fixing the point.
4. **Lemma A (= Lemma 7)** (fixed point ⇒ weight, `λ_t = λ_{t⁻¹}`): finite sums/products in ℝ.
5. **Lemma B (= Lemma 8)** (SI ratio bound uniform in ε). Deviation in bookkeeping only: instead of the
   K-to-one count, show that for every labelling σ with root `a` there is σ' with root `a'` whose
   term is at least as large (edgewise: every edge factor does not decrease, boundary labels are
   unchanged), so the ratio is at most the number of labellings — still independent of ε and y.
   The expansion of the R-fold iterate as a sum over labellings of the depth-R branch is proved
   by induction.
6. **Lemma C (= Lemma 9)** Brouwer on `C_{(1+ε)/ε}` for `ε = 1/(k+1)`, Lemma B puts the fixed points in the
   compact `C_K`, `IsCompact.tendsto_subseq`, and continuity of `(ε, y) ↦ Φ^ε(y)` at `(0, y*)`.
7. **Density** from 1 + 3–6 (the entry's own argument; CSC Thm 1.1 not used). `n = 0` is covered
   by the same argument (or trivially: the group is trivial).

No published lemma beyond Brouwer is assumed. Expected size: roughly 2000–3000 lines.

## Outcome (6 Dec 2026, 12:55 CST)

The formalization is complete: `lake build` succeeds, there is no `sorry` outside the frozen
`Statement.lean`, and `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`.
The statement adversary returned FAITHFUL, and `Statement.lean` was not changed after that
(sha256 `4b3dae89…275c`).

Differences from the plan:
- Lemma B uses a branch of depth `R+1`, where `R` is the strong-irreducibility constant, and the
  constant `K = 1 + ∑_t #labellings`. Both are independent of ε and y.
- `n = 0` is covered by the general argument; no separate case is needed.
- The proof files total about 1,700 lines.
