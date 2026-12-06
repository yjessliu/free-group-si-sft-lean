import FreeSFT.LemmaC

/-!
# Higher-block recoding (Lemma 4 of the entry) and the main theorems

For an SFT `X` with window inside `B_r`, the alphabet `Ar r X` of `B_r`-patterns of `X` and the
relations `Er` give a graph subshift `GS (Er r X)` in which every letter occurs, which is SI if
`X` is, and whose points decode to points of `X` (`dec`). Periodic points of the recoded
subshift with a prescribed letter at the identity decode to periodic points of `X` agreeing
with a given point on `B_r`.
-/

namespace FreeSFT
open FreeGroup
open scoped Classical

noncomputable section

variable {n : ℕ} {A : Type*}

/-- The ball `B_r` as a type. -/
abbrev Ball (n r : ℕ) := {h : FG n // h ∈ (ball r : Finset (FG n))}

/-- The identity as a point of the ball. -/
def ball1 (r : ℕ) : Ball n r := ⟨1, one_mem_ball r⟩

/-- Recoded alphabet: the `B_r`-patterns occurring in `X`. -/
def Ar (r : ℕ) (X : Set (FG n → A)) : Type _ :=
  {p : Ball n r → A // ∃ x ∈ X, ∀ h : Ball n r, x h.1 = p h}

instance [Fintype A] (r : ℕ) (X : Set (FG n → A)) : Fintype (Ar r X) := by
  unfold Ar; infer_instance

/-- Recoded relations: overlapping patterns agree. -/
def Er (r : ℕ) (X : Set (FG n → A)) (i : Fin n) (p q : Ar r X) : Prop :=
  ∀ h : Ball n r, ∀ hh : (FreeGroup.of i)⁻¹ * h.1 ∈ (ball r : Finset (FG n)),
    p.1 h = q.1 ⟨(FreeGroup.of i)⁻¹ * h.1, hh⟩

/-- Decoding a recoded configuration. -/
def dec {r : ℕ} {X : Set (FG n → A)} (y : FG n → Ar r X) : FG n → A :=
  fun g => (y g).1 (ball1 r)

lemma shift_mem_of_SFT {X : Set (FG n → A)} (hX : IsSFT X) {x : FG n → A} (hx : x ∈ X)
    (g : FG n) : shift g x ∈ X := by
  obtain ⟨D, P, rfl⟩ := hX
  intro k
  have := hx (g⁻¹ * k)
  simpa [shift, mul_assoc] using this

/-- Encoding a point of `X`. -/
def enc {r : ℕ} {X : Set (FG n → A)} (hX : IsSFT X) (x : FG n → A) (hx : x ∈ X) :
    FG n → Ar r X :=
  fun g => ⟨fun h => x (g * h.1), ⟨shift g⁻¹ x, shift_mem_of_SFT hX hx g⁻¹, fun h => by
    simp [shift]⟩⟩

lemma enc_mem {r : ℕ} {X : Set (FG n → A)} (hX : IsSFT X) {x : FG n → A} (hx : x ∈ X) :
    enc (r := r) hX x hx ∈ GS (Er r X) := by
  intro g i h hh
  simp [enc, mul_assoc]

/-- Chaining: `y_g(h) = y_{gh}(1)`. -/
lemma chain {r : ℕ} {X : Set (FG n → A)} {y : FG n → Ar r X} (hy : y ∈ GS (Er r X)) :
    ∀ (h : Ball n r) (g : FG n), (y g).1 h = (y (g * h.1)).1 (ball1 r) := by
  suffices H : ∀ m, ∀ (h : Ball n r), FreeGroup.norm h.1 = m →
      ∀ g, (y g).1 h = (y (g * h.1)).1 (ball1 r) from fun h => H _ h rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h hm g
    by_cases h1 : h.1 = 1
    · have : h = ball1 r := Subtype.ext h1
      subst this; simp [ball1]
    obtain ⟨d, h', hd, hlt⟩ := exists_first h.1 h1
    have hh'r : h' ∈ (ball r : Finset (FG n)) := by
      have := h.2; rw [mem_ball] at this ⊢; omega
    obtain ⟨i, s⟩ := d
    cases s with
    | true =>
      simp only [dirElt_true] at hd
      have hmem : (FreeGroup.of i)⁻¹ * h.1 ∈ (ball r : Finset (FG n)) := by
        rw [hd, inv_mul_cancel_left]; exact hh'r
      have e1 := hy g i h hmem
      have e2 := ih _ (hm ▸ hlt) ⟨h', hh'r⟩ rfl (g * FreeGroup.of i)
      rw [e1]
      have : (⟨(FreeGroup.of i)⁻¹ * h.1, hmem⟩ : Ball n r) = ⟨h', hh'r⟩ := by
        apply Subtype.ext; simp [hd]
      rw [this, e2, hd, mul_assoc]
    | false =>
      simp only [dirElt_false] at hd
      have hmem : (FreeGroup.of i)⁻¹ * h' ∈ (ball r : Finset (FG n)) := by
        rw [← hd]; exact h.2
      have e1 := hy (g * (FreeGroup.of i)⁻¹) i ⟨h', hh'r⟩ hmem
      simp only [inv_mul_cancel_right] at e1
      have e2 := ih _ (hm ▸ hlt) ⟨h', hh'r⟩ rfl (g * (FreeGroup.of i)⁻¹)
      have : (⟨(FreeGroup.of i)⁻¹ * h', hmem⟩ : Ball n r) = h := by
        apply Subtype.ext; simp [hd]
      rw [this] at e1
      rw [← e1, e2, hd, mul_assoc]

lemma dec_mem {r : ℕ} {X : Set (FG n → A)} (D : Finset (FG n)) (P : Set (D → A))
    (hDP : X = {x | ∀ g : FG n, (fun h : D => x (g * (h : FG n))) ∉ P})
    (hDr : ∀ h ∈ D, h ∈ (ball r : Finset (FG n)))
    {y : FG n → Ar r X} (hy : y ∈ GS (Er r X)) : dec y ∈ X := by
  rw [Set.ext_iff] at hDP
  refine (hDP _).2 ?_
  intro g
  obtain ⟨w, hw, hwp⟩ := (y g).2
  have := (hDP w).1 hw 1
  convert this using 2
  funext h
  rw [one_mul, dec, ← chain hy ⟨h.1, hDr h.1 h.2⟩ g, ← hwp]

lemma dec_enc {r : ℕ} {X : Set (FG n → A)} (hX : IsSFT X) {x : FG n → A} (hx : x ∈ X) :
    dec (enc (r := r) hX x hx) = x := by
  funext g; simp [dec, enc, ball1]

lemma dec_periodic {r : ℕ} {X : Set (FG n → A)} {y : FG n → Ar r X} (hy : IsPeriodic y) :
    IsPeriodic (dec y) := by
  obtain ⟨H, hH, hfix⟩ := hy
  refine ⟨H, hH, fun h hh => ?_⟩
  funext g
  have := congrFun (hfix h hh) g
  simp only [shift] at this
  simp only [shift, dec, this]

lemma allOccur_Er {r : ℕ} {X : Set (FG n → A)} (hX : IsSFT X) : AllOccur (Er r X) := by
  rintro ⟨p, w, hw, hwp⟩
  refine ⟨enc hX w hw, enc_mem hX hw, ?_⟩
  apply Subtype.ext; funext h
  simp [enc, hwp]

lemma wordDist_ge (u v h h' : FG n) :
    FreeGroup.norm (u⁻¹ * v) ≤ FreeGroup.norm h + wordDist (u * h) (v * h') +
      FreeGroup.norm h' := by
  unfold wordDist
  have e : u⁻¹ * v = h * ((u * h)⁻¹ * (v * h')) * h'⁻¹ := by group
  rw [e]
  calc FreeGroup.norm (h * ((u * h)⁻¹ * (v * h')) * h'⁻¹)
      ≤ FreeGroup.norm (h * ((u * h)⁻¹ * (v * h'))) + FreeGroup.norm h'⁻¹ :=
        FreeGroup.norm_mul_le _ _
    _ ≤ FreeGroup.norm h + FreeGroup.norm ((u * h)⁻¹ * (v * h')) + FreeGroup.norm h'⁻¹ := by
        gcongr; exact FreeGroup.norm_mul_le _ _
    _ = _ := by rw [FreeGroup.norm_inv_eq]

lemma SI_Er {r : ℕ} {X : Set (FG n → A)} (hX : IsSFT X) (D : Finset (FG n)) (P : Set (D → A))
    (hDP : X = {x | ∀ g : FG n, (fun h : D => x (g * (h : FG n))) ∉ P})
    (hDr : ∀ h ∈ D, h ∈ (ball r : Finset (FG n)))
    {R : ℕ} (hSI : SIwith X R) : SIwith (GS (Er r X)) (R + 2 * r) := by
  intro U V hUV y1 hy1 y2 hy2
  let U' := (U ×ˢ (ball r : Finset (FG n))).image fun p => p.1 * p.2
  let V' := (V ×ˢ (ball r : Finset (FG n))).image fun p => p.1 * p.2
  obtain ⟨z, hz, hzU, hzV⟩ := hSI U' V' (by
    intro u hu v hv
    obtain ⟨⟨u0, h⟩, hu0, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨⟨v0, h'⟩, hv0, rfl⟩ := Finset.mem_image.1 hv
    rw [Finset.mem_product] at hu0 hv0
    have h1 := hUV u0 hu0.1 v0 hv0.1
    have h2 := wordDist_ge u0 v0 h h'
    have h3 : FreeGroup.norm h ≤ r := mem_ball.1 hu0.2
    have h4 : FreeGroup.norm h' ≤ r := mem_ball.1 hv0.2
    unfold wordDist at h1
    simp only
    omega) (dec y1) (dec_mem D P hDP hDr hy1) (dec y2) (dec_mem D P hDP hDr hy2)
  refine ⟨enc hX z hz, enc_mem hX hz, fun u hu => ?_, fun v hv => ?_⟩
  · apply Subtype.ext; funext h
    simp only [enc]
    rw [hzU _ (Finset.mem_image.2 ⟨(u, h.1), Finset.mem_product.2 ⟨hu, h.2⟩, rfl⟩), dec,
      ← chain hy1 h u]
  · apply Subtype.ext; funext h
    simp only [enc]
    rw [hzV _ (Finset.mem_image.2 ⟨(v, h.1), Finset.mem_product.2 ⟨hv, h.2⟩, rfl⟩), dec,
      ← chain hy2 h v]

/-- **Main theorem, cylinder form** (proof). -/
theorem periodic_dense_cylinder_proof (hB : BrouwerFixedPoint) {n : ℕ} {A : Type*} [Finite A]
    (X : Set (FG n → A)) (hX : IsSFT X) (hSI : IsStronglyIrreducible X) :
    ∀ x ∈ X, ∀ F : Finset (FG n), ∃ y ∈ X, IsPeriodic y ∧ ∀ g ∈ F, y g = x g := by
  haveI := Fintype.ofFinite A
  intro x hx F
  obtain ⟨R, hR⟩ := hSI
  obtain ⟨D, P, hDP⟩ := id hX
  let r : ℕ := (D ∪ F).sup FreeGroup.norm
  have hr : ∀ h ∈ D ∪ F, h ∈ (ball r : Finset (FG n)) := fun h hh =>
    mem_ball.2 (Finset.le_sup (f := FreeGroup.norm) hh)
  let p : Ar r X := enc hX x hx 1
  obtain ⟨y, hy, hyper, hy1⟩ := graph_periodic hB (Er r X) (allOccur_Er hX)
    (SI_Er hX D P hDP (fun h hh => hr h (Finset.mem_union_left _ hh)) hR) p
  refine ⟨dec y, dec_mem D P hDP (fun h hh => hr h (Finset.mem_union_left _ hh)) hy,
    dec_periodic hyper, fun g hg => ?_⟩
  have hgr := hr g (Finset.mem_union_right _ hg)
  have := chain hy ⟨g, hgr⟩ 1
  rw [one_mul] at this
  rw [dec, ← this, hy1]
  simp [p, enc]

/-- **Main theorem, topological form** (proof). -/
theorem main_proof (hB : BrouwerFixedPoint) {n : ℕ} {A : Type*} [Finite A]
    [TopologicalSpace A] [DiscreteTopology A]
    (X : Set (FG n → A)) (hX : IsSFT X) (hSI : IsStronglyIrreducible X) :
    X ⊆ closure {y | y ∈ X ∧ IsPeriodic y} := by
  intro x hx
  rw [mem_closure_iff]
  intro o ho hxo
  obtain ⟨I, u, hu, hIu⟩ := isOpen_pi_iff.1 ho x hxo
  obtain ⟨y, hyX, hyP, hyx⟩ := periodic_dense_cylinder_proof hB X hX hSI x hx I
  refine ⟨y, hIu fun g hg => ?_, hyX, hyP⟩
  rw [hyx g hg]; exact (hu g hg).2

end

end FreeSFT
