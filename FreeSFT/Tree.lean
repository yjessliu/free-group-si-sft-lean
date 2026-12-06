import FreeSFT.Statement

/-!
# Tree geometry of the free group

Directions (generators and their inverses), finite balls, first-letter decomposition,
the parent of a vertex in the Cayley tree, and the fact that every Cayley edge joins a vertex
to its parent.
-/

namespace FreeSFT
open FreeGroup

variable {n : ℕ}

/-- A direction: a generator `i` with a sign (`true` = `a_i`, `false` = `a_i⁻¹`). -/
abbrev Dir (n : ℕ) := Fin n × Bool

/-- The inverse direction. -/
def Dir.inv (d : Dir n) : Dir n := (d.1, !d.2)

@[simp] lemma Dir.inv_inv (d : Dir n) : d.inv.inv = d := by
  obtain ⟨i, b⟩ := d; simp [Dir.inv]

lemma Dir.inv_ne (d : Dir n) : d.inv ≠ d := by
  obtain ⟨i, b⟩ := d; cases b <;> simp [Dir.inv]

/-- The group element of a direction. -/
def dirElt (d : Dir n) : FG n := FreeGroup.mk [d]

@[simp] lemma dirElt_true (i : Fin n) : dirElt (i, true) = FreeGroup.of i := rfl

lemma dirElt_inv (d : Dir n) : dirElt d.inv = (dirElt d)⁻¹ := by
  obtain ⟨i, b⟩ := d
  simp [dirElt, Dir.inv, FreeGroup.inv_mk, FreeGroup.invRev]

@[simp] lemma dirElt_false (i : Fin n) : dirElt (i, false) = (FreeGroup.of i)⁻¹ := by
  have := dirElt_inv ((i, true) : Dir n)
  simpa [Dir.inv] using this

lemma norm_dirElt (d : Dir n) : FreeGroup.norm (dirElt d) = 1 := by
  simp [dirElt, FreeGroup.norm, FreeGroup.toWord_mk]

/-! ## Balls -/

lemma finite_ball (r : ℕ) : {g : FG n | FreeGroup.norm g ≤ r}.Finite := by
  have : {l : List (Fin n × Bool) | l.length ≤ r}.Finite := List.finite_length_le _ r
  apply (this.image FreeGroup.mk).subset
  intro g hg
  exact ⟨g.toWord, hg, FreeGroup.mk_toWord⟩

/-- The ball `B_r` as a finset. -/
noncomputable def ball (r : ℕ) : Finset (FG n) := (finite_ball (n := n) r).toFinset

@[simp] lemma mem_ball {r : ℕ} {g : FG n} : g ∈ ball r ↔ FreeGroup.norm g ≤ r := by
  simp [ball]

lemma one_mem_ball (r : ℕ) : (1 : FG n) ∈ ball r := by simp

/-! ## First letter -/

lemma exists_first (g : FG n) (hg : g ≠ 1) :
    ∃ d : Dir n, ∃ h : FG n, g = dirElt d * h ∧ FreeGroup.norm h < FreeGroup.norm g := by
  rcases hw : g.toWord with _ | ⟨d, rest⟩
  · exact absurd (FreeGroup.toWord_eq_nil_iff.1 hw) hg
  · refine ⟨d, FreeGroup.mk rest, ?_, ?_⟩
    · rw [dirElt, FreeGroup.mul_mk, List.singleton_append, ← hw, FreeGroup.mk_toWord]
    · have h1 := FreeGroup.norm_mk_le (L₁ := rest)
      have h2 : FreeGroup.norm g = rest.length + 1 := by simp [FreeGroup.norm, hw]
      omega

/-! ## Parent–child structure -/

/-- `c` is the child of `p` in direction `e`: the reduced word of `c` is that of `p` followed by
`e`. -/
def IsChild (c p : FG n) (e : Dir n) : Prop := c.toWord = p.toWord ++ [e]

lemma IsChild.eq_mul {c p : FG n} {e : Dir n} (h : IsChild c p e) : c = p * dirElt e := by
  rw [← FreeGroup.mk_toWord (x := c), h, dirElt, ← FreeGroup.mul_mk, FreeGroup.mk_toWord]

lemma IsChild.norm_eq {c p : FG n} {e : Dir n} (h : IsChild c p e) :
    FreeGroup.norm c = FreeGroup.norm p + 1 := by
  unfold FreeGroup.norm; rw [h]; simp

lemma IsChild.ne_one {c p : FG n} {e : Dir n} (h : IsChild c p e) : c ≠ 1 := by
  intro hc; have := h.norm_eq; rw [hc] at this; simp at this

/-- Every Cayley edge `{g, g·d}` is a parent–child edge. -/
lemma edge_cases (g : FG n) (d : Dir n) :
    IsChild (g * dirElt d) g d ∨ IsChild g (g * dirElt d) d.inv := by
  obtain ⟨i, b⟩ := d
  have key := FreeGroup.toWord_mul_mk_eq i b g
  unfold dirElt
  by_cases hl : g.toWord.getLast? = some (i, !b)
  · right
    rw [if_pos hl] at key
    unfold IsChild
    rw [key]
    have hne : g.toWord ≠ [] := by intro h; simp [h] at hl
    have hlast : g.toWord.getLast hne = (i, !b) := by
      rw [List.getLast?_eq_some_getLast hne] at hl; exact Option.some.inj hl
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    rw [hlast]; rfl
  · left
    rw [if_neg hl] at key
    unfold IsChild; rw [key]; simp

/-- The parent of `g` in the Cayley tree rooted at `1`. -/
def gparent (g : FG n) : FG n := FreeGroup.mk g.toWord.dropLast

lemma IsChild.parent_eq {c p : FG n} {e : Dir n} (h : IsChild c p e) : gparent c = p := by
  unfold gparent; rw [h]; simp [FreeGroup.mk_toWord]

lemma IsChild.dir_unique {c p p' : FG n} {e e' : Dir n} (h : IsChild c p e)
    (h' : IsChild c p' e') : e = e' := by
  unfold IsChild at h h'
  rw [h] at h'
  have := congrArg List.getLast? h'
  simpa using this

lemma toWord_dropLast (g : FG n) : (gparent g).toWord = g.toWord.dropLast := by
  unfold gparent
  rw [FreeGroup.toWord_mk]
  apply FreeGroup.IsReduced.reduce_eq
  exact FreeGroup.isReduced_toWord.infix (List.dropLast_prefix _).isInfix

/-- The last direction of a nontrivial element. -/
def lastDir (g : FG n) (hg : g ≠ 1) : Dir n :=
  g.toWord.getLast (by rwa [Ne, FreeGroup.toWord_eq_nil_iff])

lemma isChild_parent (g : FG n) (hg : g ≠ 1) : IsChild g (gparent g) (lastDir g hg) := by
  unfold IsChild lastDir
  rw [toWord_dropLast, List.dropLast_append_getLast]

lemma norm_gparent_lt (g : FG n) (hg : g ≠ 1) :
    FreeGroup.norm (gparent g) < FreeGroup.norm g := by
  have := (isChild_parent g hg).norm_eq; omega

end FreeSFT
