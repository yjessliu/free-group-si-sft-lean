import FreeSFT.Graph

/-!
# Bowen's weight lemma (Bowen 2009, Lemma 2.3), proved

A weight positive at `a0` gives a periodic point `x` of the graph subshift with `x 1 = a0`.

1. `bowen_nat`: integer weights ⇒ permutations of a finite set ⇒ periodic point.
2. `rat_solution`: a nonnegative real solution of an integer homogeneous linear system has a
   natural-number solution with the same zero pattern (ℚ-basis of the span of the values).
3. `bowen_real`: real weights.
-/

namespace FreeSFT
open FreeGroup

variable {n : ℕ} {A : Type*} [Fintype A] [DecidableEq A]

/-- Swap the two outer coordinates of a double sigma type. -/
def sigmaSwap {B : Type*} (X : A → B → Type*) : (Σ a, Σ b, X a b) ≃ (Σ b, Σ a, X a b) where
  toFun p := ⟨p.2.1, p.1, p.2.2⟩
  invFun p := ⟨p.2.1, p.1, p.2.2⟩
  left_inv p := rfl
  right_inv p := rfl

/-- Bowen's lemma for natural-number weights. -/
theorem bowen_nat (E : Fin n → A → A → Prop) (W : A → ℕ) (Wi : Fin n → A → A → ℕ)
    (hrow : ∀ i a, ∑ b, Wi i a b = W a) (hcol : ∀ i b, ∑ a, Wi i a b = W b)
    (hsupp : ∀ i a b, 0 < Wi i a b → E i a b) (a0 : A) (ha0 : 0 < W a0) :
    ∃ x ∈ GS E, IsPeriodic x ∧ x 1 = a0 := by
  classical
  let K := Σ a, Fin (W a)
  let outE : ∀ i, K ≃ Σ a, Σ b, Fin (Wi i a b) := fun i =>
    Equiv.sigmaCongrRight fun a => Fintype.equivOfCardEq (by simp [hrow])
  let inE : ∀ i, K ≃ Σ b, Σ a, Fin (Wi i a b) := fun i =>
    Equiv.sigmaCongrRight fun b => Fintype.equivOfCardEq (by simp [hcol])
  let π : Fin n → Equiv.Perm K := fun i =>
    (outE i).trans ((sigmaSwap (fun a b => Fin (Wi i a b))).trans (inE i).symm)
  have hπ : ∀ i (k : K), 0 < Wi i k.1 (π i k).1 := by
    intro i k
    obtain ⟨a, x⟩ := k
    set o := Fintype.equivOfCardEq (α := Fin (W a)) (β := Σ b, Fin (Wi i a b))
      (by simp [hrow]) x with ho
    have h1 : (π i ⟨a, x⟩).1 = o.1 := by
      simp only [π, outE, inE, Equiv.trans_apply, Equiv.sigmaCongrRight_apply, sigmaSwap,
        Equiv.coe_fn_mk, Equiv.sigmaCongrRight_symm]
      rfl
    rw [h1]
    exact Fin.pos o.2
  let σ : FG n →* Equiv.Perm K := FreeGroup.lift fun i => (π i)⁻¹
  let k0 : K := ⟨a0, ⟨0, ha0⟩⟩
  let x : FG n → A := fun f => ((σ f)⁻¹ k0).1
  have hstep : ∀ f i, (σ (f * FreeGroup.of i))⁻¹ k0 = π i ((σ f)⁻¹ k0) := by
    intro f i
    simp [σ, FreeGroup.lift_apply_of, mul_inv_rev, Equiv.Perm.mul_apply]
  refine ⟨x, ?_, ?_, ?_⟩
  · intro f i
    apply hsupp
    show 0 < Wi i ((σ f)⁻¹ k0).1 ((σ (f * FreeGroup.of i))⁻¹ k0).1
    rw [hstep]; exact hπ _ _
  · refine ⟨σ.ker, inferInstance, ?_⟩
    intro h hh
    funext f
    have hσ : σ h = 1 := MonoidHom.mem_ker.1 hh
    simp only [shift, x, _root_.map_mul, _root_.map_inv, hσ, inv_one, one_mul]
  · show ((σ 1)⁻¹ k0).1 = a0
    rw [_root_.map_one]; rfl

/-- Rational (natural-number) solutions with the same zero pattern. -/
theorem rat_solution {ι J : Type*} [Fintype ι] [Fintype J] (c : J → ι → ℤ) (w : ι → ℝ)
    (hw0 : ∀ i, 0 ≤ w i) (hw : ∀ j, ∑ i, (c j i : ℝ) * w i = 0) :
    ∃ m : ι → ℕ, (∀ j, ∑ i, c j i * (m i : ℤ) = 0) ∧
      (∀ i, 0 < w i → 0 < m i) ∧ (∀ i, w i = 0 → m i = 0) := by
  classical
  -- Step 1: a rational solution.
  let V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range w)
  haveI : FiniteDimensional ℚ V := FiniteDimensional.span_of_finite ℚ (Set.finite_range w)
  let b := Module.finBasis ℚ V
  let wv : ι → V := fun i => ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩
  let r : ι → Fin (Module.finrank ℚ V) → ℚ := fun i k => b.repr (wv i) k
  have hexp : ∀ i, w i = ∑ k, (r i k : ℝ) * (b k : ℝ) := by
    intro i
    have := b.sum_repr (wv i)
    have h2 := congrArg (fun v : V => (v : ℝ)) this
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    rw [← show (wv i : ℝ) = w i from rfl, ← h2]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Rat.smul_def]
  have hcoef : ∀ j k, ∑ i, (c j i : ℚ) * r i k = 0 := by
    intro j k
    have hv : (∑ i, (c j i : ℚ) • wv i) = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, Rat.smul_def,
        Rat.cast_intCast, wv]
      exact hw j
    have := congrArg (fun v => b.repr v k) hv
    simpa [map_sum, r] using this
  have hzero : ∀ i, w i = 0 → ∀ k, r i k = 0 := by
    intro i hi k
    have : wv i = 0 := Subtype.ext hi
    simp [r, this]
  -- approximate the basis vectors by rationals
  let f : (Fin (Module.finrank ℚ V) → ℝ) → ι → ℝ := fun s i => ∑ k, (r i k : ℝ) * s k
  have hf : Continuous f := by fun_prop
  let U : Set (Fin (Module.finrank ℚ V) → ℝ) := {s | ∀ i, 0 < w i → 0 < f s i}
  have hU : IsOpen U := by
    have : U = ⋂ i ∈ (Finset.univ.filter fun i => 0 < w i), {s | 0 < f s i} := by
      ext s; simp [U]
    rw [this]
    refine isOpen_biInter_finset fun i _ => ?_
    exact isOpen_lt continuous_const ((continuous_apply i).comp hf)
  have hs0 : (fun k => (b k : ℝ)) ∈ U := by
    intro i hi; simp only [f]; rw [← hexp]; exact hi
  have hdense : DenseRange (Pi.map fun _ : Fin (Module.finrank ℚ V) => (Rat.cast : ℚ → ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  obtain ⟨s, hsU⟩ := hdense.exists_mem_open hU ⟨_, hs0⟩
  let q : ι → ℚ := fun i => ∑ k, r i k * s k
  have hqf : ∀ i, (q i : ℝ) = f (Pi.map (fun _ => (Rat.cast : ℚ → ℝ)) s) i := by
    intro i; simp [q, f]
  have hq_eq : ∀ j, ∑ i, (c j i : ℚ) * q i = 0 := by
    intro j
    simp only [q, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := hcoef j k
    calc ∑ i, (c j i : ℚ) * (r i k * s k) = (∑ i, (c j i : ℚ) * r i k) * s k := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [this, zero_mul]
  have hq_pos : ∀ i, 0 < w i → 0 < q i := by
    intro i hi
    have := hsU i hi
    rw [← hqf] at this; exact_mod_cast this
  have hq_zero : ∀ i, w i = 0 → q i = 0 := by
    intro i hi; simp [q, hzero i hi]
  have hq_nonneg : ∀ i, 0 ≤ q i := by
    intro i
    rcases (hw0 i).lt_or_eq with h | h
    · exact (hq_pos i h).le
    · rw [hq_zero i h.symm]
  -- Step 2: clear denominators.
  let D : ℕ := ∏ i, (q i).den
  have hD : 0 < D := Finset.prod_pos fun i _ => (q i).den_pos
  have hint : ∀ i, ∃ z : ℤ, (z : ℚ) = q i * D := by
    intro i
    refine ⟨(q i).num * ∏ j ∈ Finset.univ.erase i, ((q j).den : ℤ), ?_⟩
    simp only [D, Nat.cast_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => ((q j).den : ℚ)) (Finset.mem_univ i)]
    push_cast
    rw [← mul_assoc, Rat.mul_den_eq_num]
  choose z hz using hint
  refine ⟨fun i => (z i).toNat, ?_, ?_, ?_⟩
  · have hznn : ∀ i, 0 ≤ z i := fun i => by
      have : (0 : ℚ) ≤ z i := by rw [hz]; exact mul_nonneg (hq_nonneg i) (by positivity)
      exact_mod_cast this
    intro j
    have htn : ∀ i, ((z i).toNat : ℤ) = z i := fun i => Int.toNat_of_nonneg (hznn i)
    simp_rw [htn]
    have : ((∑ i, c j i * z i : ℤ) : ℚ) = 0 := by
      push_cast
      rw [Finset.sum_congr rfl fun i _ => by rw [hz]]
      rw [show (∑ i, (c j i : ℚ) * (q i * D)) = (∑ i, (c j i : ℚ) * q i) * D by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring]
      rw [hq_eq, zero_mul]
    exact_mod_cast this
  · intro i hi
    have : (0 : ℚ) < z i := by rw [hz]; exact mul_pos (hq_pos i hi) (by exact_mod_cast hD)
    have : 0 < z i := by exact_mod_cast this
    show 0 < (z i).toNat
    omega
  · intro i hi
    have : (z i : ℚ) = 0 := by rw [hz, hq_zero i hi, zero_mul]
    have : z i = 0 := by exact_mod_cast this
    simp [this]

/-- Coefficients of the row/column-sum equations of a weight.
Variables: `inl a ↦ W a`, `inr (i,a,b) ↦ W_i(a,b)`. -/
def wcoef : ((Fin n × A) ⊕ (Fin n × A)) → (A ⊕ (Fin n × A × A)) → ℤ
  | .inl (i, a), .inl a' => if a' = a then -1 else 0
  | .inl (i, a), .inr (i', a', _) => if i' = i ∧ a' = a then 1 else 0
  | .inr (i, b), .inl b' => if b' = b then -1 else 0
  | .inr (i, b), .inr (i', _, b') => if i' = i ∧ b' = b then 1 else 0

omit [DecidableEq A] in
lemma wcoef_row [DecidableEq A] {R : Type*} [CommRing R] (v : A ⊕ (Fin n × A × A) → R)
    (i : Fin n) (a : A) :
    ∑ k, (wcoef (Sum.inl (i, a)) k : R) * v k = (∑ b, v (.inr (i, a, b))) - v (.inl a) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, wcoef]
  simp [ite_and, Finset.sum_ite_eq', sub_eq_add_neg, add_comm]

omit [DecidableEq A] in
lemma wcoef_col [DecidableEq A] {R : Type*} [CommRing R] (v : A ⊕ (Fin n × A × A) → R)
    (i : Fin n) (b : A) :
    ∑ k, (wcoef (Sum.inr (i, b)) k : R) * v k = (∑ a, v (.inr (i, a, b))) - v (.inl b) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, wcoef]
  simp [ite_and, Finset.sum_ite_eq', sub_eq_add_neg, add_comm]

/-- **Bowen's weight lemma** for real weights positive on every letter. -/
theorem bowen_real (E : Fin n → A → A → Prop) (W : A → ℝ) (Wi : Fin n → A → A → ℝ)
    (hWi : ∀ i a b, 0 ≤ Wi i a b) (hpos : ∀ a, 0 < W a)
    (hrow : ∀ i a, ∑ b, Wi i a b = W a) (hcol : ∀ i b, ∑ a, Wi i a b = W b)
    (hsupp : ∀ i a b, 0 < Wi i a b → E i a b) (a0 : A) :
    ∃ x ∈ GS E, IsPeriodic x ∧ x 1 = a0 := by
  classical
  let w : A ⊕ (Fin n × A × A) → ℝ := fun k => match k with
    | .inl a => W a
    | .inr (i, a, b) => Wi i a b
  have hw0 : ∀ k, 0 ≤ w k := by
    rintro (a | ⟨i, a, b⟩)
    · exact (hpos a).le
    · exact hWi i a b
  have hw : ∀ j, ∑ k, (wcoef j k : ℝ) * w k = 0 := by
    rintro (⟨i, a⟩ | ⟨i, b⟩)
    · rw [wcoef_row]; simp [w, hrow]
    · rw [wcoef_col]; simp [w, hcol]
  obtain ⟨m, hm, hmpos, hmzero⟩ := rat_solution wcoef w hw0 hw
  refine bowen_nat E (fun a => m (.inl a)) (fun i a b => m (.inr (i, a, b))) ?_ ?_ ?_ a0
    (hmpos _ (hpos a0))
  · intro i a
    have := hm (.inl (i, a))
    have h' := wcoef_row (R := ℤ) (fun k => (m k : ℤ)) i a
    simp only [Int.cast_id] at h'
    rw [h'] at this
    have h2 : ((∑ b, m (.inr (i, a, b)) : ℕ) : ℤ) = (m (.inl a) : ℤ) := by
      push_cast; linarith
    exact_mod_cast h2
  · intro i b
    have := hm (.inr (i, b))
    have h' := wcoef_col (R := ℤ) (fun k => (m k : ℤ)) i b
    simp only [Int.cast_id] at h'
    rw [h'] at this
    have h2 : ((∑ a, m (.inr (i, a, b)) : ℕ) : ℤ) = (m (.inl b) : ℤ) := by
      push_cast; linarith
    exact_mod_cast h2
  · intro i a b hab
    apply hsupp
    rcases (hWi i a b).lt_or_eq with h | h
    · exact h
    · have := hmzero (.inr (i, a, b)) h.symm
      have h3 : ¬ (0 < m (.inr (i, a, b))) := by rw [this]; exact lt_irrefl 0
      exact absurd hab h3

end FreeSFT
