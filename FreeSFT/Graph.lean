import FreeSFT.Tree

/-!
# Graph (nearest-neighbour) subshifts on the free group

`GS E = {x | ∀ g i, E i (x g) (x (g * a_i))}`. Facts (i) and (ii) of the entry.
-/

namespace FreeSFT
open FreeGroup

variable {n : ℕ} {A : Type*}

/-- The relation in direction `d`: `E_i` for `a_i`, its transpose for `a_i⁻¹`. -/
def Erel (E : Fin n → A → A → Prop) : Dir n → A → A → Prop
  | (i, true), a, b => E i a b
  | (i, false), a, b => E i b a

lemma Erel_inv (E : Fin n → A → A → Prop) (d : Dir n) (a b : A) :
    Erel E d.inv a b ↔ Erel E d b a := by
  obtain ⟨i, s⟩ := d; cases s <;> rfl

/-- The graph subshift of `E`. -/
def GS (E : Fin n → A → A → Prop) : Set (FG n → A) :=
  {x | ∀ g : FG n, ∀ i : Fin n, E i (x g) (x (g * FreeGroup.of i))}

lemma mem_GS_iff {E : Fin n → A → A → Prop} {x : FG n → A} :
    x ∈ GS E ↔ ∀ g : FG n, ∀ d : Dir n, Erel E d (x g) (x (g * dirElt d)) := by
  constructor
  · intro hx g d
    obtain ⟨i, s⟩ := d
    cases s
    · have := hx (g * (FreeGroup.of i)⁻¹) i
      simpa [Erel] using this
    · simpa [Erel] using hx g i
  · intro hx g i
    simpa [Erel] using hx g (i, true)

lemma shift_mem_GS {E : Fin n → A → A → Prop} {x : FG n → A} (hx : x ∈ GS E) (g : FG n) :
    shift g x ∈ GS E := by
  intro h i
  simpa [shift, mul_assoc] using hx (g⁻¹ * h) i

/-- Every letter occurs at the identity of some point. -/
def AllOccur (E : Fin n → A → A → Prop) : Prop := ∀ a : A, ∃ x ∈ GS E, x 1 = a

/-- Fact (i): every letter has a neighbour in every direction. -/
lemma exists_succ {E : Fin n → A → A → Prop} (hocc : AllOccur E) (d : Dir n) (a : A) :
    ∃ b, Erel E d a b := by
  obtain ⟨x, hx, h1⟩ := hocc a
  refine ⟨x (1 * dirElt d), ?_⟩
  rw [← h1]; exact mem_GS_iff.1 hx 1 d

/-- Fact (ii): a pattern legal on the parent-child edges of a parent-closed set extends to a
point of the graph subshift. -/
theorem extend_pattern {E : Fin n → A → A → Prop} (hocc : AllOccur E) (S : Set (FG n))
    (hpar : ∀ g ∈ S, g ≠ 1 → gparent g ∈ S) (p : FG n → A)
    (hleg : ∀ c ∈ S, ∀ q e, IsChild c q e → Erel E e (p q) (p c)) :
    ∃ x ∈ GS E, ∀ g ∈ S, x g = p g := by
  classical
  let step : Dir n → A → A := fun d a => Classical.choose (exists_succ hocc d a)
  have hstep : ∀ d a, Erel E d a (step d a) := fun d a =>
    Classical.choose_spec (exists_succ hocc d a)
  -- define the extension by recursion on the word length
  let x : FG n → A := fun g =>
    (WellFounded.fix (measure (fun g : FG n => FreeGroup.norm g)).wf
      (fun g ih => if g ∈ S then p g else if hg : g = 1 then p 1 else
        step (lastDir g hg) (ih (gparent g) (norm_gparent_lt g hg))) g)
  have hx : ∀ g, x g = if g ∈ S then p g else if hg : g = 1 then p 1 else
      step (lastDir g hg) (x (gparent g)) := by
    intro g
    exact WellFounded.fix_eq _ _ _
  refine ⟨x, ?_, ?_⟩
  · -- every parent-child edge is legal
    have child : ∀ c q e, IsChild c q e → Erel E e (x q) (x c) := by
      intro c q e hc
      have hc1 := hc.ne_one
      have hq := hc.parent_eq
      have he := hc.dir_unique (isChild_parent c hc1)
      by_cases hS : c ∈ S
      · have hqS : q ∈ S := hq ▸ hpar c hS hc1
        rw [hx c, if_pos hS, hx q, if_pos hqS]
        exact hleg c hS q e hc
      · rw [hx c, if_neg hS, dif_neg hc1, he, ← hq]
        exact hstep _ _
    rw [mem_GS_iff]
    intro g d
    rcases edge_cases g d with h | h
    · exact child _ _ _ h
    · have := child _ _ _ h
      rwa [Erel_inv] at this
  · intro g hg
    rw [hx g, if_pos hg]

end FreeSFT
