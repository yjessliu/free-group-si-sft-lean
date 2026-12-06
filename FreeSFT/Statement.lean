import Mathlib

/-!
# Statement: strongly irreducible SFTs on free groups have dense periodic points

Formal statement of the main theorem of the entry
`open-problems-ai-round-1/entries/free-group-si-sft-periodic-points/entry.tex`
(Theorem 1 there):

  *Let `n ≥ 1` and let `X ⊆ A^{F_n}` be a nonempty strongly irreducible SFT.
   Then the periodic points of `X` are dense in `X`.*

Conventions follow Section 2 of the entry:
* `FG n = FreeGroup (Fin n)`, word length `FreeGroup.norm`, `d(g,h) = |g⁻¹h|`;
* the shift is `(g · x)_h = x_{g⁻¹h}`;
* an SFT is given by a finite window `D` and a set `P` of forbidden patterns on `D`:
  `x ∈ X ↔ ∀ g, (h ↦ x_{gh})|_D ∉ P`;
* strong irreducibility with constant `R` (only for finite `U, V`, as the entry says
  "We only use finite U, V"; this is a weaker hypothesis than the general one);
* `x` is periodic iff its stabilizer contains a finite-index subgroup
  (equivalently: the stabilizer has finite index, i.e. the orbit is finite).

**Assumption.** Brouwer's fixed-point theorem is not in Mathlib (at the pinned revision), so it
is taken as an explicit hypothesis `BrouwerFixedPoint` of the main theorems (no `axiom`).

Deviations from the entry's wording, all of which make the formal theorem *stronger*:
nonemptiness of `X` is not assumed, `n = 0` is allowed, and strong irreducibility is only
assumed for finite sets `U, V`.
-/

namespace FreeSFT

/-- The free group on `n` generators `a_0, …, a_{n-1}`. -/
abbrev FG (n : ℕ) := FreeGroup (Fin n)

/-- Word-metric distance `d(g,h) = |g⁻¹ h|` (length of the reduced word). -/
def wordDist {n : ℕ} (g h : FG n) : ℕ := FreeGroup.norm (g⁻¹ * h)

/-- The shift action: `(shift g x) h = x (g⁻¹ * h)`. -/
def shift {n : ℕ} {A : Type*} (g : FG n) (x : FG n → A) : FG n → A :=
  fun h => x (g⁻¹ * h)

/-- `X` is a subshift of finite type: there is a finite window `D` and a set `P` of forbidden
patterns on `D` such that `x ∈ X` iff no translate `h ↦ x (g * h)` (`h ∈ D`) lies in `P`. -/
def IsSFT {n : ℕ} {A : Type*} (X : Set (FG n → A)) : Prop :=
  ∃ (D : Finset (FG n)) (P : Set (D → A)),
    X = {x | ∀ g : FG n, (fun h : D => x (g * (h : FG n))) ∉ P}

/-- Strong irreducibility (for finite `U, V`): there is `R` such that any two points of `X` can
be glued along any two finite sets at distance `≥ R`. -/
def IsStronglyIrreducible {n : ℕ} {A : Type*} (X : Set (FG n → A)) : Prop :=
  ∃ R : ℕ, ∀ U V : Finset (FG n), (∀ u ∈ U, ∀ v ∈ V, R ≤ wordDist u v) →
    ∀ x ∈ X, ∀ y ∈ X, ∃ z ∈ X, (∀ u ∈ U, z u = x u) ∧ (∀ v ∈ V, z v = y v)

/-- `x` is periodic: it is fixed by every element of some finite-index subgroup
(equivalently, its stabilizer has finite index / its orbit is finite). -/
def IsPeriodic {n : ℕ} {A : Type*} (x : FG n → A) : Prop :=
  ∃ H : Subgroup (FG n), H.FiniteIndex ∧ ∀ h ∈ H, shift h x = x

/-- **Brouwer's fixed-point theorem** (assumed, not proved here): every continuous self-map of a
nonempty compact convex subset of `ℝ^d` has a fixed point. -/
def BrouwerFixedPoint : Prop :=
  ∀ (d : ℕ) (K : Set (Fin d → ℝ)), IsCompact K → Convex ℝ K → K.Nonempty →
    ∀ f : (Fin d → ℝ) → (Fin d → ℝ), ContinuousOn f K → Set.MapsTo f K K →
      ∃ p ∈ K, f p = p

/-- **Main theorem, cylinder form.** Assuming Brouwer's theorem: in a strongly irreducible SFT on
a free group, every point can be approximated on any finite set by a periodic point of `X`. -/
theorem periodic_dense_cylinder (hB : BrouwerFixedPoint) {n : ℕ} {A : Type*} [Finite A]
    (X : Set (FG n → A)) (hX : IsSFT X) (hSI : IsStronglyIrreducible X) :
    ∀ x ∈ X, ∀ F : Finset (FG n), ∃ y ∈ X, IsPeriodic y ∧ ∀ g ∈ F, y g = x g := by
  sorry

/-- **Main theorem (Theorem 1 of the entry), topological form.** Assuming Brouwer's theorem, the
periodic points of a strongly irreducible SFT on a free group are dense in it (product topology,
discrete alphabet). -/
theorem main (hB : BrouwerFixedPoint) {n : ℕ} {A : Type*} [Finite A]
    [TopologicalSpace A] [DiscreteTopology A]
    (X : Set (FG n → A)) (hX : IsSFT X) (hSI : IsStronglyIrreducible X) :
    X ⊆ closure {y | y ∈ X ∧ IsPeriodic y} := by
  sorry

end FreeSFT
