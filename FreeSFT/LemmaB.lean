import FreeSFT.Branch

/-!
# Lemma B: the strong-irreducibility ratio bound, uniform in `ε`

Geometry of the branch `V k t` inside the free group (`emb v = mk (path v)`), the component
`P₀` of vertices joined to the root by allowed edges, and the comparison: for every labelling
`σ` with root letter `a` there is a labelling `σ'` with root letter `a'` whose term is at least
as large. Hence `(Phat ε)^[R] y t a ≤ K · (Phat ε)^[R] y t a'` with `K` the number of
labellings (independent of `ε` and `y`).
-/

namespace FreeSFT
open FreeGroup
open scoped Classical

noncomputable section

variable {n : ℕ}

/-! ## Geometry of the branch -/

/-- The reduced word of a branch vertex. -/
def path : (k : ℕ) → (t : Dir n) → V k t → List (Dir n)
  | 0, _, v => isEmptyElim v
  | k + 1, t, v => V.cases [t] (fun t' w => t :: path k t'.1 w) v

/-- The parent of a branch vertex (`none` = the root). -/
def par : (k : ℕ) → (t : Dir n) → V k t → Option (V k t)
  | 0, _, v => isEmptyElim v
  | k + 1, t, v => V.cases none
      (fun t' w => some ((par k t'.1 w).elim V.top (V.sub t'))) v

/-- The direction of the edge entering a branch vertex. -/
def dir : (k : ℕ) → (t : Dir n) → V k t → Dir n
  | 0, _, v => isEmptyElim v
  | k + 1, t, v => V.cases t (fun t' w => dir k t'.1 w) v

/-- The group element of a branch vertex. -/
def emb (k : ℕ) (t : Dir n) (v : V k t) : FG n := FreeGroup.mk (path k t v)

/-- The group element of the parent (`1` for the root). -/
def pemb (k : ℕ) (t : Dir n) (v : V k t) : FG n := (par k t v).elim 1 (emb k t)

/-- The word of the parent. -/
def ppath (k : ℕ) (t : Dir n) (v : V k t) : List (Dir n) := (par k t v).elim [] (path k t)

/-- A leaf: a vertex at depth `k`. -/
def IsLeaf (k : ℕ) (t : Dir n) (v : V k t) : Prop := (path k t v).length = k

lemma path_head : ∀ (k : ℕ) (t : Dir n) (v : V k t), ∃ rest, path k t v = t :: rest
  | 0, _, v => isEmptyElim v
  | k + 1, t, v => V.cases (motive := fun v => ∃ rest, path (k + 1) t v = t :: rest)
      ⟨[], rfl⟩ (fun t' w => ⟨path k t'.1 w, rfl⟩) v

lemma path_reduced : ∀ (k : ℕ) (t : Dir n) (v : V k t), FreeGroup.IsReduced (path k t v)
  | 0, _, v => isEmptyElim v
  | k + 1, t, v => by
    refine V.cases (motive := fun v => FreeGroup.IsReduced (path (k + 1) t v))
      FreeGroup.IsReduced.singleton (fun t' w => ?_) v
    show FreeGroup.IsReduced (t :: path k t'.1 w)
    obtain ⟨rest, hr⟩ := path_head k t'.1 w
    have hred := path_reduced k t'.1 w
    rw [hr] at hred ⊢
    rw [FreeGroup.isReduced_cons_cons]
    refine ⟨fun h1 => ?_, hred⟩
    by_contra h2
    apply t'.2
    obtain ⟨⟨i, b⟩, h⟩ := t'
    obtain ⟨j, c⟩ := t
    simp only at h1 h2 ⊢
    subst h1
    cases b <;> cases c <;> simp_all [Dir.inv]

lemma toWord_emb (k : ℕ) (t : Dir n) (v : V k t) : (emb k t v).toWord = path k t v := by
  unfold emb
  rw [FreeGroup.toWord_mk]
  exact (path_reduced k t v).reduce_eq

lemma norm_emb (k : ℕ) (t : Dir n) (v : V k t) :
    FreeGroup.norm (emb k t v) = (path k t v).length := by
  rw [FreeGroup.norm, toWord_emb]

lemma path_eq : ∀ (k : ℕ) (t : Dir n) (v : V k t), path k t v = ppath k t v ++ [dir k t v]
  | 0, _, v => isEmptyElim v
  | k + 1, t, v => by
    refine V.cases (motive := fun v => path (k + 1) t v = ppath (k + 1) t v ++ [dir (k + 1) t v])
      rfl (fun t' w => ?_) v
    have ih := path_eq k t'.1 w
    show t :: path k t'.1 w = ((par k t'.1 w).elim V.top (V.sub t') |> path (k + 1) t) ++
      [dir k t'.1 w]
    rw [ih]
    unfold ppath
    cases par k t'.1 w with
    | none => rfl
    | some p => rfl

lemma isChild_emb (k : ℕ) (t : Dir n) (v : V k t) :
    IsChild (emb k t v) (pemb k t v) (dir k t v) := by
  unfold IsChild
  rw [toWord_emb, path_eq]
  congr 1
  unfold pemb ppath
  cases par k t v with
  | none => simp
  | some p => simp [toWord_emb]

lemma path_injective : ∀ (k : ℕ) (t : Dir n) (v w : V k t), path k t v = path k t w → v = w
  | 0, _, v, _, _ => isEmptyElim v
  | k + 1, t, v, w, h => by
    revert h
    refine V.cases (motive := fun v => path (k + 1) t v = path (k + 1) t w → v = w) ?_ ?_ v
    · refine V.cases (motive := fun w => path (k + 1) t V.top = path (k + 1) t w → V.top = w)
        (fun _ => rfl) (fun t' w' h => ?_) w
      exfalso
      obtain ⟨rest, hr⟩ := path_head k t'.1 w'
      change [t] = t :: path k t'.1 w' at h
      rw [hr] at h; simp at h
    · intro t₁ v₁
      refine V.cases (motive := fun w => path (k + 1) t (V.sub t₁ v₁) = path (k + 1) t w →
        V.sub t₁ v₁ = w) (fun h => ?_) (fun t₂ v₂ h => ?_) w
      · exfalso
        obtain ⟨rest, hr⟩ := path_head k t₁.1 v₁
        change t :: path k t₁.1 v₁ = [t] at h
        rw [hr] at h; simp at h
      · change t :: path k t₁.1 v₁ = t :: path k t₂.1 v₂ at h
        have h' := List.cons.inj h |>.2
        obtain ⟨r1, h1⟩ := path_head k t₁.1 v₁
        obtain ⟨r2, h2⟩ := path_head k t₂.1 v₂
        have ht : t₁ = t₂ := by
          apply Subtype.ext
          rw [h1, h2] at h'
          exact (List.cons.inj h').1
        subst ht
        rw [path_injective k t₁.1 v₁ v₂ h']

lemma emb_injective (k : ℕ) (t : Dir n) : Function.Injective (emb k t) := by
  intro v w h
  apply path_injective
  rw [← toWord_emb, ← toWord_emb, h]

lemma emb_ne_one (k : ℕ) (t : Dir n) (v : V k t) : emb k t v ≠ 1 :=
  (isChild_emb k t v).ne_one

variable {A : Type*} [Fintype A]

/-- The label of the parent (the root letter `a` for depth-one vertices). -/
def plab : (k : ℕ) → (t : Dir n) → A → (V k t → A) → V k t → A
  | 0, _, _, _, v => isEmptyElim v
  | k + 1, t, a, σ, v => V.cases a (fun t' w => plab k t'.1 (σ V.top) (restr σ t') w) v

/-- `v` is joined to the root by a path of allowed edges. -/
def InP0 (E : Fin n → A → A → Prop) : (k : ℕ) → (t : Dir n) → A → (V k t → A) → V k t → Prop
  | 0, _, _, _, v => isEmptyElim v
  | k + 1, t, a, σ, v => V.cases (Erel E t a (σ V.top))
      (fun t' w => Erel E t a (σ V.top) ∧ InP0 E k t'.1 (σ V.top) (restr σ t') w) v

lemma plab_eq : ∀ (k : ℕ) (t : Dir n) (a : A) (σ : V k t → A) (v : V k t),
    plab k t a σ v = (par k t v).elim a σ
  | 0, _, _, _, v => isEmptyElim v
  | k + 1, t, a, σ, v => by
    refine V.cases (motive := fun v => plab (k + 1) t a σ v = (par (k + 1) t v).elim a σ)
      rfl (fun t' w => ?_) v
    show plab k t'.1 (σ V.top) (restr σ t') w =
      σ ((par k t'.1 w).elim V.top (V.sub t'))
    rw [plab_eq k t'.1]
    cases par k t'.1 w with
    | none => rfl
    | some p => rfl

lemma inP0_iff (E : Fin n → A → A → Prop) : ∀ (k : ℕ) (t : Dir n) (a : A) (σ : V k t → A)
    (v : V k t), InP0 E k t a σ v ↔
      Erel E (dir k t v) (plab k t a σ v) (σ v) ∧ ∀ p, par k t v = some p → InP0 E k t a σ p
  | 0, _, _, _, v => isEmptyElim v
  | k + 1, t, a, σ, v => by
    refine V.cases (motive := fun v => InP0 E (k + 1) t a σ v ↔
      Erel E (dir (k + 1) t v) (plab (k + 1) t a σ v) (σ v) ∧
        ∀ p, par (k + 1) t v = some p → InP0 E (k + 1) t a σ p) ?_ (fun t' w => ?_) v
    · show Erel E t a (σ V.top) ↔ Erel E t a (σ V.top) ∧ ∀ p, (none : Option _) = some p → _
      simp
    · have ih := inP0_iff E k t'.1 (σ V.top) (restr σ t') w
      show (Erel E t a (σ V.top) ∧ InP0 E k t'.1 (σ V.top) (restr σ t') w) ↔
        Erel E (dir k t'.1 w) (plab k t'.1 (σ V.top) (restr σ t') w) (σ (V.sub t' w)) ∧
          ∀ p, some ((par k t'.1 w).elim V.top (V.sub t')) = some p → InP0 E (k + 1) t a σ p
      rw [ih]
      cases hp : par k t'.1 w with
      | none =>
        simp only [Option.elim, Option.some.injEq, forall_eq', restr]
        change _ ↔ _ ∧ Erel E t a (σ V.top)
        simp only [reduceCtorEq, false_implies, implies_true, and_true]
        tauto
      | some p =>
        simp only [Option.elim, Option.some.injEq, forall_eq', restr]
        change _ ↔ _ ∧ (Erel E t a (σ V.top) ∧ InP0 E k t'.1 (σ V.top) (restr σ t') p)
        constructor
        · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, h3⟩
        · rintro ⟨h2, h1, h3⟩; exact ⟨h1, h2, h3⟩

lemma isLeaf_top_iff (k : ℕ) (t : Dir n) : IsLeaf (k + 1) t V.top ↔ k = 0 := by
  show [t].length = k + 1 ↔ k = 0
  simp only [List.length_singleton]; omega

lemma isLeaf_sub_iff (k : ℕ) (t : Dir n) (t' : Sub t) (w : V k t'.1) :
    IsLeaf (k + 1) t (V.sub t' w) ↔ IsLeaf k t'.1 w := by
  show (t :: path k t'.1 w).length = k + 1 ↔ (path k t'.1 w).length = k
  simp

/-! ## Domination -/

/-- Edgewise domination implies domination of the terms. -/
theorem F_mono (E : Fin n → A → A → Prop) {ε : ℝ} (hε : 0 ≤ ε) {y : Dir n → A → ℝ}
    (hy : ∀ t a, 0 ≤ y t a) : ∀ (k : ℕ) (t : Dir n) (a a' : A) (σ σ' : V k t → A),
    (k = 0 → a = a') →
    (∀ v, ind E (dir k t v) (plab k t a σ v) (σ v) ≤ ind E (dir k t v) (plab k t a' σ' v) (σ' v)) →
    (∀ v, IsLeaf k t v → σ v = σ' v) →
    F E ε y k t a σ ≤ F E ε y k t a' σ'
  | 0, t, a, a', σ, σ', h0, _, _ => by rw [h0 rfl]; exact le_refl (y t a')
  | k + 1, t, a, a', σ, σ', _, hedge, hleaf => by
    show (ind E t a (σ V.top) + ε) * ∏ t' : Sub t, F E ε y k t'.1 (σ V.top) (restr σ t') ≤
      (ind E t a' (σ' V.top) + ε) * ∏ t' : Sub t, F E ε y k t'.1 (σ' V.top) (restr σ' t')
    apply mul_le_mul (add_le_add_left (hedge V.top) ε)
    · apply Finset.prod_le_prod₀ (fun t' _ => F_nonneg E hε hy _ _ _ _)
      intro t' _
      apply F_mono E hε hy k t'.1
      · intro hk; exact hleaf V.top ((isLeaf_top_iff k t).2 hk)
      · intro w; exact hedge (V.sub t' w)
      · intro w hw; exact hleaf (V.sub t' w) ((isLeaf_sub_iff k t t' w).2 hw)
    · exact Finset.prod_nonneg fun t' _ => F_nonneg E hε hy _ _ _ _
    · exact add_nonneg (ind_nonneg E _ _ _) hε

/-- Strong irreducibility of a set of configurations with a given constant. -/
def SIwith {B : Type*} (X : Set (FG n → B)) (R : ℕ) : Prop :=
  ∀ U V : Finset (FG n), (∀ u ∈ U, ∀ v ∈ V, R ≤ wordDist u v) →
    ∀ x ∈ X, ∀ y ∈ X, ∃ z ∈ X, (∀ u ∈ U, z u = x u) ∧ (∀ v ∈ V, z v = y v)

/-- **Core of Lemma B**: re-rooting a labelling at another letter without decreasing its
term. -/
theorem exists_better (E : Fin n → A → A → Prop) (hocc : AllOccur E) {R : ℕ}
    (hSI : SIwith (GS E) R) {ε : ℝ} (hε : 0 ≤ ε) {y : Dir n → A → ℝ}
    (hy : ∀ t a, 0 ≤ y t a) (k : ℕ) (hk : R ≤ k) (t : Dir n) (a a' : A)
    (σ : V k t → A) (hk0 : k ≠ 0) :
    ∃ σ' : V k t → A, F E ε y k t a σ ≤ F E ε y k t a' σ' := by
  classical
  let P0 : V k t → Prop := InP0 E k t a σ
  -- the pattern on the group
  let S : Set (FG n) := {g | g = 1 ∨ ∃ v, P0 v ∧ emb k t v = g}
  let p : FG n → A := fun g => if h : ∃ v, P0 v ∧ emb k t v = g then σ h.choose else a
  have hp_emb : ∀ v, P0 v → p (emb k t v) = σ v := by
    intro v hv
    have h : ∃ w, P0 w ∧ emb k t w = emb k t v := ⟨v, hv, rfl⟩
    simp only [p, dif_pos h]
    rw [emb_injective k t h.choose_spec.2]
  have hp_one : p 1 = a := by
    simp only [p]
    rw [dif_neg]
    rintro ⟨v, _, hv⟩; exact emb_ne_one k t v hv
  have hp_pemb : ∀ v, P0 v → p (pemb k t v) = plab k t a σ v := by
    intro v hv
    rw [plab_eq]
    unfold pemb
    cases hpar : par k t v with
    | none => simp [hp_one]
    | some q =>
      have hq : P0 q := ((inP0_iff E k t a σ v).1 hv).2 q hpar
      simp [hp_emb q hq]
  obtain ⟨x0, hx0, hx0S⟩ := extend_pattern hocc S (by
      rintro g (rfl | ⟨v, hv, rfl⟩) hg1
      · exact absurd rfl hg1
      · rw [(isChild_emb k t v).parent_eq]
        unfold pemb
        cases hpar : par k t v with
        | none => left; rfl
        | some q => right; exact ⟨q, ((inP0_iff E k t a σ v).1 hv).2 q hpar, rfl⟩) p (by
      rintro c (rfl | ⟨v, hv, rfl⟩) q e hc
      · exact absurd rfl hc.ne_one
      · have hq := hc.parent_eq
        rw [(isChild_emb k t v).parent_eq] at hq
        have he := hc.dir_unique (isChild_emb k t v)
        subst hq; subst he
        rw [hp_emb v hv, hp_pemb v hv]
        exact ((inP0_iff E k t a σ v).1 hv).1)
  obtain ⟨w, hw, hw1⟩ := hocc a'
  let Vset : Finset (FG n) :=
    (Finset.univ.filter fun v => P0 v ∧ IsLeaf k t v).image (emb k t)
  obtain ⟨z, hz, hz1, hzV⟩ := hSI {1} Vset (by
      intro u hu v hv
      rw [Finset.mem_singleton] at hu; subst hu
      obtain ⟨v', hv', rfl⟩ := Finset.mem_image.1 hv
      rw [Finset.mem_filter] at hv'
      unfold wordDist
      rw [inv_one, one_mul, norm_emb, hv'.2.2]
      exact hk) w hw x0 hx0
  have hz1' : z 1 = a' := by rw [hz1 1 (Finset.mem_singleton_self _), hw1]
  let σ' : V k t → A := fun v => if P0 v then z (emb k t v) else σ v
  refine ⟨σ', F_mono E hε hy k t a a' σ σ' (fun h => absurd h hk0) ?_ ?_⟩
  · intro v
    by_cases hv : P0 v
    · -- the new edge lies in `z`, hence is allowed
      have hlab : plab k t a' σ' v = z (pemb k t v) := by
        rw [plab_eq]; unfold pemb
        cases hpar : par k t v with
        | none => simp [hz1']
        | some q =>
          have hq : P0 q := ((inP0_iff E k t a σ v).1 hv).2 q hpar
          simp [σ', hq]
      have hnew : Erel E (dir k t v) (plab k t a' σ' v) (σ' v) := by
        rw [hlab]
        simp only [σ', if_pos hv]
        rw [(isChild_emb k t v).eq_mul]
        exact mem_GS_iff.1 hz _ _
      have : ind E (dir k t v) (plab k t a' σ' v) (σ' v) = 1 := by simp [ind, hnew]
      rw [this]; exact ind_le_one E _ _ _
    · by_cases hpar : ∀ q, par k t v = some q → P0 q
      · -- the old edge was forbidden
        have hold : ¬ Erel E (dir k t v) (plab k t a σ v) (σ v) := fun h =>
          hv ((inP0_iff E k t a σ v).2 ⟨h, hpar⟩)
        have : ind E (dir k t v) (plab k t a σ v) (σ v) = 0 := by simp [ind, hold]
        rw [this]; exact ind_nonneg E _ _ _
      · -- the edge is unchanged
        push_neg at hpar
        obtain ⟨q, hq, hqP⟩ := hpar
        have h1 : plab k t a' σ' v = plab k t a σ v := by
          rw [plab_eq, plab_eq, hq]; simp [σ', hqP]
        have h2 : σ' v = σ v := by simp [σ', hv]
        rw [h1, h2]
  · intro v hleaf
    by_cases hv : P0 v
    · simp only [σ', if_pos hv]
      rw [hzV (emb k t v) (Finset.mem_image.2 ⟨v, by simp [hv, hleaf], rfl⟩),
        hx0S _ (Or.inr ⟨v, hv, rfl⟩), hp_emb v hv]
    · simp [σ', hv]

/-- **Lemma B** (unnormalised form). -/
theorem iterate_ratio (E : Fin n → A → A → Prop) (hocc : AllOccur E) {R : ℕ}
    (hSI : SIwith (GS E) R) {ε : ℝ} (hε : 0 ≤ ε) {y : Dir n → A → ℝ}
    (hy : ∀ t a, 0 ≤ y t a) (t : Dir n) (a a' : A) :
    (Phat E ε)^[R + 1] y t a ≤
      (Fintype.card (V (R + 1) t → A) : ℝ) * (Phat E ε)^[R + 1] y t a' := by
  classical
  rw [iterate_Phat_eq_sum, iterate_Phat_eq_sum]
  have hb := fun σ => exists_better E hocc hSI hε hy (R + 1) (Nat.le_succ R) t a a' σ
    (Nat.succ_ne_zero R)
  choose g hg using hb
  calc ∑ σ, F E ε y (R + 1) t a σ ≤ ∑ σ : V (R + 1) t → A, F E ε y (R + 1) t a' (g σ) :=
        Finset.sum_le_sum fun σ _ => hg σ
    _ ≤ ∑ _σ : V (R + 1) t → A, ∑ τ, F E ε y (R + 1) t a' τ :=
        Finset.sum_le_sum fun σ _ => Finset.single_le_sum
          (fun τ _ => F_nonneg E hε hy _ _ _ τ) (Finset.mem_univ _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end

end FreeSFT
