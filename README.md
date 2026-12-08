# Lean formalization: strongly irreducible SFTs on free groups have dense periodic points

> **Status.** Proved by Claude (Anthropic) agents in a human-designed research program. The mathematics, the Lean code and this README
> were produced by Claude agents in an automated research program. The Lean statement was reviewed against the
> mathematics by an independent AI reviewer (verdict: faithful), and the Lean kernel checks the proof. The only
> assumption is Brouwer's fixed-point theorem (see below). Novelty is provisional.
> Write-up with the full argument and the literature search: aiXiv:2612.02320, https://aixiv.online/abs/2612.02320

This is a Lean 4 + Mathlib formalization of the main theorem of the accompanying write-up. It answers V. Salo's questions
on whether strongly irreducible (and contractible) SFTs on free groups have dense periodic points, and Poirier–Salo's
Question 6.16 (arXiv:2401.16774):

> Let `X ⊆ A^{F_n}` be a strongly irreducible subshift of finite type (SFT) on the free group
> `F_n`. Then the periodic points of `X` are dense in `X`.

Lean proves only this strongly irreducible theorem. Contractibility is not defined in Lean. The
contractible case and Question 6.16 follow from it via Poirier–Salo's Lemma 6.13 (contractible
SFTs are strongly irreducible), which is cited from the literature and not formalized.

Status (6 Dec 2026): it compiles, with no `sorry` in any proof file.
`#print axioms` shows only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`.

## The one assumption: Brouwer's fixed-point theorem

**Brouwer's fixed-point theorem is assumed, not proved.** Mathlib (at the pinned version) does
not contain it. A search found no Brouwer, Schauder, Kakutani or Sperner theorem.

The assumption is an explicit hypothesis of the main theorems, not a Lean `axiom`. It is stated
in `FreeSFT/Statement.lean` as

```lean
def BrouwerFixedPoint : Prop :=
  ∀ (d : ℕ) (K : Set (Fin d → ℝ)), IsCompact K → Convex ℝ K → K.Nonempty →
    ∀ f : (Fin d → ℝ) → (Fin d → ℝ), ContinuousOn f K → Set.MapsTo f K K →
      ∃ p ∈ K, f p = p
```

In words: every continuous map from a nonempty compact convex subset of `ℝ^d` to itself has a
fixed point. This is the classical theorem, so the hypothesis is true and the main theorems
are not vacuous. It is used exactly once, in Lemma C, for the softened message map on a compact
convex polytope.

Everything else from the entry is proved in Lean, including Bowen's weight lemma (Bowen 2009,
Lemma 2.3). Nothing else is assumed.

## The statements (frozen in `FreeSFT/Statement.lean`)

```lean
theorem periodic_dense_cylinder (hB : BrouwerFixedPoint) {n : ℕ} {A : Type*} [Finite A]
    (X : Set (FG n → A)) (hX : IsSFT X) (hSI : IsStronglyIrreducible X) :
    ∀ x ∈ X, ∀ F : Finset (FG n), ∃ y ∈ X, IsPeriodic y ∧ ∀ g ∈ F, y g = x g

theorem main (hB : BrouwerFixedPoint) {n : ℕ} {A : Type*} [Finite A]
    [TopologicalSpace A] [DiscreteTopology A]
    (X : Set (FG n → A)) (hX : IsSFT X) (hSI : IsStronglyIrreducible X) :
    X ⊆ closure {y | y ∈ X ∧ IsPeriodic y}
```

**Definitions**, as in Section 2 of the entry:
- `FG n` is the free group on `n` generators.
- `wordDist g h` is the length of the reduced word of `g⁻¹h`.
- `shift g x = (h ↦ x (g⁻¹ h))`.
- An SFT is given by a finite window `D` and a set `P` of forbidden patterns on `D`.
- Strong irreducibility means there is an `R` such that any two points can be glued on any two
  finite sets at distance at least `R`.
- A point is periodic when some subgroup of finite index fixes it.

**The independent statement check** returned FAITHFUL with no changes.

**Differences from the entry.** Each makes the formal theorem stronger:
- `X` need not be nonempty.
- `n = 0` is allowed.
- Strong irreducibility is only assumed for finite sets.

`FreeSFT/Check.lean` checks that the proofs `periodic_dense_cylinder_proof` and `main_proof`
have exactly the frozen types. `Axioms.lean` prints their axioms.

## Where each step of the entry lives

| Entry | Lean file | Main result |
|---|---|---|
| Tree facts: every edge joins a parent and a child; finite balls | `Tree.lean` | `edge_cases`, `finite_ball` |
| Facts (i) and (ii): legal patterns extend to points | `Graph.lean` | `exists_succ`, `extend_pattern` |
| Bowen's weight lemma (Lemma 6), with the rational-weight step | `Bowen.lean` | `bowen_nat`, `rat_solution`, `bowen_real` |
| Tree recursion; Lemma A = Lemma 7 (`λ_t = λ_{t⁻¹}`, weight) | `Messages.lean` | `periodic_of_fixedPoint` |
| Expansion of the R-fold iterate over labellings of the branch | `Branch.lean` | `iterate_Phat_eq_sum` |
| Lemma B = Lemma 8 (strong-irreducibility ratio bound, uniform in ε) | `LemmaB.lean` | `exists_better`, `iterate_ratio` |
| Lemma C = Lemma 9 (Brouwer, ε → 0) | `LemmaC.lean` | `exists_pos_fixedPoint`, `graph_periodic` |
| Lemma 4 (higher-block recoding) and density | `Main.lean` | `chain`, `SI_Er`, `periodic_dense_cylinder_proof`, `main_proof` |

## Small differences in the proof (not in the statement)

- **Lemma B.** The entry shows the map σ ↦ σ' is at most K-to-one. The Lean proof uses a
  simpler fact: for each labelling σ with root letter `a`, there is one labelling σ' with root
  letter `a'` whose term is at least as large. The check is edge by edge: no edge factor gets
  smaller, and the depth-R labels stay the same.

  So the ratio is at most the total number of labellings of the branch. That number is larger
  than the entry's `|A|^N`, but it still does not depend on ε or y, which is all the argument
  needs. The branch has depth `R+1`, where `R` is the strong-irreducibility constant.
- **Bowen's lemma.** The entry says "the polyhedron has a rational point". Lean proves this
  directly:
  1. Take the finitely many real weight values and choose a basis over ℚ for the numbers they
     span.
  2. The integer row and column equations then hold separately for each basis coordinate.
  3. Replace the basis numbers by nearby rationals. This keeps the equations, the zeros and the
     positive entries.
  4. Clear denominators to get whole-number weights.
- **Lemma C.** The limit as ε → 0 uses continuity of `(ε, y) ↦ Φ^ε(y)` at `(0, y*)`, instead of
  uniform convergence.
- **The recoding** proves only what density needs: decoding lands in `X`, strong irreducibility
  passes to the recoded subshift with constant `R + 2r`, every recoded letter occurs, and
  periodicity is kept.

## Building

```
lake exe cache get    # download compiled Mathlib
lake build            # builds everything, including the type checks against the frozen statements
lake env lean Axioms.lean
```

The toolchain is `leanprover/lean4:v4.37.0-rc1`, with Mathlib at tag `v4.37.0-rc1`. The proof
files total about 1600 lines.

## The paper

The accompanying AI-generated note is in `paper/free-group-si-sft-periodic-points.pdf`; it is the version posted as aiXiv:2612.02320 v2 (https://aixiv.online/abs/2612.02320).

## Author

Jessica Liu, CUNY Graduate Center.
