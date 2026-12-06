import FreeSFT.Bowen

/-!
# Messages, the tree recursion, and Lemma A

`Phat ε y t a = ∑_b (1_{E_t}(a,b) + ε) ∏_{t' ≠ t⁻¹} y_{t'}(b)` and its normalisation `Phi`.
Lemma A: a positive fixed point of `Phi 0` gives a weight positive on every letter, hence
(Bowen) periodic points with every letter at the identity.
-/

namespace FreeSFT
open FreeGroup
open scoped Classical

noncomputable section

variable {n : ℕ} {A : Type*} [Fintype A]

/-- Indicator of the relation in direction `t`. -/
def ind (E : Fin n → A → A → Prop) (t : Dir n) (a b : A) : ℝ := if Erel E t a b then 1 else 0

lemma ind_inv (E : Fin n → A → A → Prop) (t : Dir n) (a b : A) :
    ind E t.inv b a = ind E t a b := by
  simp only [ind, Erel_inv]

lemma ind_nonneg (E : Fin n → A → A → Prop) (t : Dir n) (a b : A) : 0 ≤ ind E t a b := by
  unfold ind; split_ifs <;> norm_num

lemma ind_le_one (E : Fin n → A → A → Prop) (t : Dir n) (a b : A) : ind E t a b ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

/-- Product of the messages from all directions except `t`. -/
def prodExcept (y : Dir n → A → ℝ) (t : Dir n) (b : A) : ℝ :=
  ∏ t' ∈ Finset.univ.erase t, y t' b

/-- Unnormalised tree recursion. -/
def Phat (E : Fin n → A → A → Prop) (ε : ℝ) (y : Dir n → A → ℝ) (t : Dir n) (a : A) : ℝ :=
  ∑ b, (ind E t a b + ε) * prodExcept y t.inv b

/-- Normalised tree recursion. -/
def Phi (E : Fin n → A → A → Prop) (ε : ℝ) (y : Dir n → A → ℝ) (t : Dir n) (a : A) : ℝ :=
  Phat E ε y t a / ∑ a', Phat E ε y t a'

lemma prodExcept_mul (y : Dir n → A → ℝ) (t : Dir n) (b : A) :
    prodExcept y t b * y t b = ∏ t', y t' b := by
  unfold prodExcept
  rw [mul_comm]; exact Finset.mul_prod_erase _ (fun t' => y t' b) (Finset.mem_univ t)

lemma prodExcept_pos {y : Dir n → A → ℝ} (hy : ∀ t a, 0 < y t a) (t : Dir n) (b : A) :
    0 < prodExcept y t b :=
  Finset.prod_pos fun t' _ => hy t' b

/-- **Lemma A.** A positive fixed point of `Phi 0` yields periodic points with any prescribed
letter at the identity. -/
theorem periodic_of_fixedPoint (E : Fin n → A → A → Prop) (y : Dir n → A → ℝ)
    (hy : ∀ t a, 0 < y t a) (hfix : Phi E 0 y = y) (a0 : A) :
    ∃ x ∈ GS E, IsPeriodic x ∧ x 1 = a0 := by
  classical
  let lam : Dir n → ℝ := fun t => ∑ a', Phat E 0 y t a'
  have hPhat_nn : ∀ t a, 0 ≤ Phat E 0 y t a := fun t a =>
    Finset.sum_nonneg fun b _ => mul_nonneg (by simpa using ind_nonneg E t a b)
      (prodExcept_pos hy _ _).le
  have hlam : ∀ t, 0 < lam t := by
    intro t
    rcases (Finset.sum_nonneg fun a _ => hPhat_nn t a : 0 ≤ lam t).lt_or_eq with h | h
    · exact h
    · exfalso
      let a := a0
      have := congrFun (congrFun hfix t) a
      simp only [Phi] at this
      rw [show (∑ a', Phat E 0 y t a') = 0 from h.symm, div_zero] at this
      exact (hy t a).ne this
  have hPhat : ∀ t a, Phat E 0 y t a = lam t * y t a := by
    intro t a
    have := congrFun (congrFun hfix t) a
    simp only [Phi] at this
    rw [← this, mul_div_cancel₀ _ (hlam t).ne']
  -- the weight
  let W : A → ℝ := fun a => ∏ t, y t a
  let Wt : Dir n → A → A → ℝ := fun t a b =>
    (lam t)⁻¹ * prodExcept y t a * ind E t a b * prodExcept y t.inv b
  have hWt_nn : ∀ t a b, 0 ≤ Wt t a b := fun t a b =>
    mul_nonneg (mul_nonneg (mul_nonneg (inv_nonneg.2 (hlam t).le) (prodExcept_pos hy _ _).le)
      (ind_nonneg E t a b)) (prodExcept_pos hy _ _).le
  have hrow : ∀ t a, ∑ b, Wt t a b = W a := by
    intro t a
    have h1 : ∑ b, Wt t a b = (lam t)⁻¹ * prodExcept y t a * Phat E 0 y t a := by
      simp only [Wt, Phat, add_zero, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    rw [h1, hPhat]
    show _ = ∏ t', y t' a
    rw [← prodExcept_mul y t a]
    field_simp [(hlam t).ne']
  have hsym : ∀ t a b, lam t.inv * Wt t.inv b a = lam t * Wt t a b := by
    intro t a b
    simp only [Wt, Dir.inv_inv, ind_inv]
    field_simp [(hlam t).ne', (hlam t.inv).ne']
  have hWpos : ∀ a, 0 < W a := fun a => Finset.prod_pos fun t _ => hy t a
  have htot : ∀ t, ∑ a, ∑ b, Wt t a b = ∑ a, W a := fun t =>
    Finset.sum_congr rfl fun a _ => hrow t a
  have hlam_eq : ∀ t, lam t.inv = lam t := by
    intro t
    have hT : 0 < ∑ a, W a := by
      obtain ⟨a1⟩ : Nonempty A := ⟨a0⟩
      exact Finset.sum_pos (fun a _ => hWpos a) ⟨a1, Finset.mem_univ _⟩
    have e1 : lam t.inv * ∑ a, ∑ b, Wt t.inv b a = lam t * ∑ a, ∑ b, Wt t a b := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hsym t a b
    have e2 : ∑ a, ∑ b, Wt t.inv b a = ∑ a, W a := by
      rw [Finset.sum_comm]; exact htot t.inv
    rw [e2, htot t] at e1
    exact mul_right_cancel₀ hT.ne' e1
  have hcol : ∀ t b, ∑ a, Wt t a b = W b := by
    intro t b
    rw [← hrow t.inv b]
    refine Finset.sum_congr rfl fun a _ => ?_
    have := hsym t a b
    rw [hlam_eq] at this
    exact (mul_left_cancel₀ (hlam t).ne' this).symm
  refine bowen_real E W (fun i => Wt (i, true)) (fun i => hWt_nn _) hWpos
    (fun i => hrow _) (fun i => hcol _) ?_ a0
  intro i a b hab
  by_contra hE
  have : ind E (i, true) a b = 0 := by simp [ind, Erel, hE]
  simp [Wt, this] at hab

end

end FreeSFT
