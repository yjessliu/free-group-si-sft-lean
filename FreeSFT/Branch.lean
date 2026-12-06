import FreeSFT.Messages

/-!
# The depth-`k` branch and the expansion of the iterated tree recursion

`V k t` is the set of vertices at depths `1..k` of the branch of the Cayley tree below the
root in direction `t`: either the child `none` (depth 1), or a vertex of the branch `V (k-1) t'`
hanging below that child in a direction `t' ≠ t⁻¹`.

`F k t a σ` is the contribution of the labelling `σ` (root letter `a`) to `(Phat ε)^[k] y t a`,
and `iterate_Phat_eq_sum` proves `(Phat ε)^[k] y t a = ∑_σ F k t a σ`.
-/

namespace FreeSFT
open FreeGroup
open scoped Classical

noncomputable section

variable {n : ℕ}

/-- Directions allowed below a vertex entered in direction `t`. -/
abbrev Sub (t : Dir n) := {t' : Dir n // t' ≠ t.inv}

/-- Vertices at depths `1..k` of the branch in direction `t`. -/
def V : ℕ → Dir n → Type
  | 0, _ => Empty
  | k + 1, t => Option (Σ t' : Sub t, V k t'.1)

instance instIsEmptyV (t : Dir n) : IsEmpty (V 0 t) := inferInstanceAs (IsEmpty Empty)

instance instFintypeV : (k : ℕ) → (t : Dir n) → Fintype (V k t)
  | 0, _ => inferInstanceAs (Fintype Empty)
  | k + 1, t =>
    have := fun t' : Dir n => instFintypeV k t'
    inferInstanceAs (Fintype (Option (Σ t' : Sub t, V k t'.1)))

/-- The depth-one vertex. -/
def V.top {k : ℕ} {t : Dir n} : V (k + 1) t := (none : Option (Σ t' : Sub t, V k t'.1))

/-- A vertex of a sub-branch, seen in the branch. -/
def V.sub {k : ℕ} {t : Dir n} (t' : Sub t) (v : V k t'.1) : V (k + 1) t :=
  (some ⟨t', v⟩ : Option (Σ t' : Sub t, V k t'.1))

/-- Induction principle on `V (k+1) t`. -/
@[elab_as_elim]
def V.cases {k : ℕ} {t : Dir n} {motive : V (k + 1) t → Sort*}
    (top : motive V.top) (sub : ∀ t' v, motive (V.sub t' v)) (v : V (k + 1) t) : motive v :=
  match (v : Option (Σ t' : Sub t, V k t'.1)) with
  | none => top
  | some ⟨t', w⟩ => sub t' w

@[simp] lemma V.cases_top {k : ℕ} {t : Dir n} {motive : V (k + 1) t → Sort*} (top sub) :
    V.cases (motive := motive) top sub V.top = top := rfl

@[simp] lemma V.cases_sub {k : ℕ} {t : Dir n} {motive : V (k + 1) t → Sort*} (top sub) (t' v) :
    V.cases (motive := motive) top sub (V.sub t' v) = sub t' v := rfl

lemma V.sub_injective {k : ℕ} {t : Dir n} {t₁ t₂ : Sub t} {v₁ : V k t₁.1} {v₂ : V k t₂.1}
    (h : V.sub t₁ v₁ = V.sub t₂ v₂) : (⟨t₁, v₁⟩ : Σ t' : Sub t, V k t'.1) = ⟨t₂, v₂⟩ :=
  Option.some.inj h

lemma V.top_ne_sub {k : ℕ} {t : Dir n} (t' : Sub t) (v : V k t'.1) :
    (V.top : V (k + 1) t) ≠ V.sub t' v :=
  fun h => (Option.some_ne_none (⟨t', v⟩ : Σ t' : Sub t, V k t'.1)) h.symm

variable {A : Type*} [Fintype A]

/-- Restriction of a labelling of the branch to the sub-branch below `t'`. -/
def restr {k : ℕ} {t : Dir n} (σ : V (k + 1) t → A) (t' : Sub t) : V k t'.1 → A :=
  fun w => σ (V.sub t' w)

/-- Labellings of `V (k+1) t` = a letter at the top vertex and labellings of the sub-branches. -/
def labEquiv (k : ℕ) (t : Dir n) :
    (V (k + 1) t → A) ≃ A × (∀ t' : Sub t, V k t'.1 → A) where
  toFun σ := (σ V.top, restr σ)
  invFun p := fun v => V.cases (motive := fun _ => A) p.1 (fun t' w => p.2 t' w) v
  left_inv σ := by
    funext v
    exact V.cases (motive := fun v => V.cases (motive := fun _ => A) (σ V.top)
      (fun t' w => restr σ t' w) v = σ v) rfl (fun _ _ => rfl) v
  right_inv p := rfl

/-- The contribution of a labelling to the iterate. -/
def F (E : Fin n → A → A → Prop) (ε : ℝ) (y : Dir n → A → ℝ) :
    (k : ℕ) → (t : Dir n) → A → (V k t → A) → ℝ
  | 0, t, a, _ => y t a
  | k + 1, t, a, σ => (ind E t a (σ V.top) + ε) *
      ∏ t' : Sub t, F E ε y k t'.1 (σ V.top) (restr σ t')

lemma prodExcept_eq_sub (z : Dir n → A → ℝ) (t : Dir n) (b : A) :
    prodExcept z t.inv b = ∏ t' : Sub t, z t'.1 b := by
  unfold prodExcept
  exact Finset.prod_subtype _ (fun t' => by simp) (fun t' => z t' b)

/-- Expansion of the iterated unnormalised recursion as a sum over labellings of the branch. -/
theorem iterate_Phat_eq_sum (E : Fin n → A → A → Prop) (ε : ℝ) (y : Dir n → A → ℝ)
    (k : ℕ) : ∀ t a, (Phat E ε)^[k] y t a = ∑ σ : V k t → A, F E ε y k t a σ := by
  induction k with
  | zero =>
    intro t a
    simp [F]
  | succ k ih =>
    intro t a
    rw [Function.iterate_succ_apply']
    rw [← (labEquiv k t).symm.sum_comp, Fintype.sum_prod_type]
    show ∑ b, (ind E t a b + ε) * prodExcept ((Phat E ε)^[k] y) t.inv b = _
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [prodExcept_eq_sub]
    simp_rw [ih]
    rw [Fintype.prod_sum, Finset.mul_sum]
    rfl

lemma F_nonneg (E : Fin n → A → A → Prop) {ε : ℝ} (hε : 0 ≤ ε) {y : Dir n → A → ℝ}
    (hy : ∀ t a, 0 ≤ y t a) : ∀ k t a σ, 0 ≤ F E ε y k t a σ := by
  intro k
  induction k with
  | zero => intro t a σ; exact hy t a
  | succ k ih =>
    intro t a σ
    exact mul_nonneg (add_nonneg (ind_nonneg E t a _) hε)
      (Finset.prod_nonneg fun t' _ => ih _ _ _)

end

end FreeSFT
