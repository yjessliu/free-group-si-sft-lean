import FreeSFT.LemmaB

/-!
# Lemma C: a positive fixed point of the tree recursion, and periodic points of SI graph
subshifts

Brouwer (assumed, `BrouwerFixedPoint`) for the softened map `Phi ε` on the compact convex set
`CM ((1+ε)/ε)`; Lemma B puts the fixed points in `CM K` with `K` independent of `ε`;
compactness and continuity at `ε = 0` give a positive fixed point of `Phi 0`; Lemma A and
Bowen's lemma give periodic points with every letter at the identity.
-/

namespace FreeSFT
open FreeGroup Filter Topology
open scoped Classical

noncomputable section

variable {n : ℕ} {A : Type*} [Fintype A]

/-! ## Positivity and scaling -/

lemma Phat_nonneg (E : Fin n → A → A → Prop) {ε : ℝ} (hε : 0 ≤ ε) {y : Dir n → A → ℝ}
    (hy : ∀ t a, 0 ≤ y t a) (t : Dir n) (a : A) : 0 ≤ Phat E ε y t a :=
  Finset.sum_nonneg fun b _ => mul_nonneg (add_nonneg (ind_nonneg E t a b) hε)
    (Finset.prod_nonneg fun t' _ => hy t' b)

lemma Phat_pos (E : Fin n → A → A → Prop) (hocc : AllOccur E) {ε : ℝ} (hε : 0 ≤ ε)
    {y : Dir n → A → ℝ} (hy : ∀ t a, 0 < y t a) (t : Dir n) (a : A) : 0 < Phat E ε y t a := by
  obtain ⟨b, hb⟩ := exists_succ hocc t a
  apply Finset.sum_pos' (fun b _ => mul_nonneg (add_nonneg (ind_nonneg E t a b) hε)
    (prodExcept_pos hy _ _).le)
  refine ⟨b, Finset.mem_univ _, mul_pos ?_ (prodExcept_pos hy _ _)⟩
  have : ind E t a b = 1 := by simp [ind, hb]
  rw [this]; linarith

lemma sum_Phat_pos (E : Fin n → A → A → Prop) (hocc : AllOccur E) {ε : ℝ} (hε : 0 ≤ ε)
    {y : Dir n → A → ℝ} (hy : ∀ t a, 0 < y t a) (t : Dir n) [Nonempty A] :
    0 < ∑ a, Phat E ε y t a :=
  Finset.sum_pos (fun a _ => Phat_pos E hocc hε hy t a) Finset.univ_nonempty

lemma Phi_pos (E : Fin n → A → A → Prop) (hocc : AllOccur E) {ε : ℝ} (hε : 0 ≤ ε)
    {y : Dir n → A → ℝ} (hy : ∀ t a, 0 < y t a) (t : Dir n) (a : A) : 0 < Phi E ε y t a := by
  haveI : Nonempty A := ⟨a⟩
  exact div_pos (Phat_pos E hocc hε hy t a) (sum_Phat_pos E hocc hε hy t)

lemma Phat_smul (E : Fin n → A → A → Prop) (ε : ℝ) (c : Dir n → ℝ) (z : Dir n → A → ℝ)
    (t : Dir n) (a : A) :
    Phat E ε (fun t a => c t * z t a) t a = (∏ t' ∈ Finset.univ.erase t.inv, c t') *
      Phat E ε z t a := by
  unfold Phat prodExcept
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.prod_mul_distrib]; ring

lemma Phi_smul (E : Fin n → A → A → Prop) (ε : ℝ) {c : Dir n → ℝ} (hc : ∀ t, 0 < c t)
    (z : Dir n → A → ℝ) : Phi E ε (fun t a => c t * z t a) = Phi E ε z := by
  funext t a
  unfold Phi
  simp_rw [Phat_smul]
  rw [← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Finset.prod_pos fun t' _ => hc t').ne'

lemma iterate_pos (E : Fin n → A → A → Prop) (hocc : AllOccur E) {ε : ℝ} (hε : 0 ≤ ε)
    {y : Dir n → A → ℝ} (hy : ∀ t a, 0 < y t a) (k : ℕ) :
    ∀ t a, 0 < (Phat E ε)^[k] y t a := by
  induction k with
  | zero => exact hy
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact Phat_pos E hocc hε ih

/-- The normalised iterate is a positive rescaling of the unnormalised one. -/
lemma iterate_Phi_eq (E : Fin n → A → A → Prop) (hocc : AllOccur E) {ε : ℝ} (hε : 0 ≤ ε)
    {y : Dir n → A → ℝ} (hy : ∀ t a, 0 < y t a) [Nonempty A] (k : ℕ) :
    ∃ c : Dir n → ℝ, (∀ t, 0 < c t) ∧
      (Phi E ε)^[k + 1] y = fun t a => c t * (Phat E ε)^[k + 1] y t a := by
  induction k with
  | zero =>
    refine ⟨fun t => (∑ a, Phat E ε y t a)⁻¹, fun t => inv_pos.2 (sum_Phat_pos E hocc hε hy t),
      ?_⟩
    funext t a
    simp [Phi, div_eq_inv_mul]
  | succ k ih =>
    obtain ⟨c, hc, hk⟩ := ih
    have hpos := iterate_pos E hocc hε hy (k + 1)
    refine ⟨fun t => (∑ a, Phat E ε ((Phat E ε)^[k + 1] y) t a)⁻¹,
      fun t => inv_pos.2 (sum_Phat_pos E hocc hε hpos t), ?_⟩
    rw [Function.iterate_succ_apply', hk, Phi_smul E ε hc]
    funext t a
    show Phat E ε ((Phat E ε)^[k + 1] y) t a / _ = _ * (Phat E ε)^[k + 1 + 1] y t a
    rw [Function.iterate_succ_apply' (Phat E ε) (k + 1), div_eq_inv_mul]

/-! ## The sets `CM M` -/

/-- Message families (probability vectors) with all ratios at most `M`. -/
def CM (M : ℝ) : Set (Dir n → A → ℝ) :=
  {y | (∀ t a, 0 ≤ y t a) ∧ (∀ t, ∑ a, y t a = 1) ∧ ∀ t a a', y t a ≤ M * y t a'}

lemma pos_of_mem_CM {M : ℝ} {y : Dir n → A → ℝ} (hy : y ∈ CM M) : ∀ t a, 0 < y t a := by
  intro t a
  obtain ⟨h0, h1, h2⟩ := hy
  by_contra hneg
  have hz : y t a = 0 := le_antisymm (not_lt.1 hneg) (h0 t a)
  have : ∀ a', y t a' = 0 := fun a' =>
    le_antisymm (by have := h2 t a' a; rwa [hz, mul_zero] at this) (h0 t a')
  have := h1 t
  simp [*] at this

lemma isCompact_CM (M : ℝ) : IsCompact (CM (n := n) (A := A) M) := by
  have hbox : IsCompact (Set.pi Set.univ fun _ : Dir n =>
      Set.pi Set.univ fun _ : A => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hca : ∀ t a, Continuous fun y : Dir n → A → ℝ => y t a := fun t a =>
    (continuous_apply a).comp (continuous_apply t)
  have hclosed : IsClosed (CM (n := n) (A := A) M) := by
    have : CM (n := n) (A := A) M =
        (⋂ t, ⋂ a, {y | 0 ≤ y t a}) ∩ (⋂ t, {y | ∑ a, y t a = 1}) ∩
          (⋂ t, ⋂ a, ⋂ a', {y | y t a ≤ M * y t a'}) := by
      ext y; simp only [CM, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq, and_assoc]
    rw [this]
    refine ((isClosed_iInter fun t => isClosed_iInter fun a => ?_).inter
      (isClosed_iInter fun t => ?_)).inter
      (isClosed_iInter fun t => isClosed_iInter fun a => isClosed_iInter fun a' => ?_)
    · exact isClosed_le continuous_const (hca t a)
    · exact isClosed_eq (continuous_finsetSum _ fun a _ => hca t a) continuous_const
    · exact isClosed_le (hca t a) (continuous_const.mul (hca t a'))
  refine hbox.of_isClosed_subset hclosed ?_
  intro y hy t _ a _
  refine ⟨hy.1 t a, ?_⟩
  rw [← hy.2.1 t]
  exact Finset.single_le_sum (fun a _ => hy.1 t a) (Finset.mem_univ a)

lemma convex_CM (M : ℝ) : Convex ℝ (CM (n := n) (A := A) M) := by
  intro y hy z hz α β hα hβ hαβ
  refine ⟨fun t a => ?_, fun t => ?_, fun t a a' => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg hα (hy.1 t a)) (mul_nonneg hβ (hz.1 t a))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hy.2.1 t, hz.2.1 t]
    linarith
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hy.2.2 t a a'
    have h2 := hz.2.2 t a a'
    nlinarith [mul_le_mul_of_nonneg_left h1 hα, mul_le_mul_of_nonneg_left h2 hβ]

lemma nonempty_CM {M : ℝ} (hM : 1 ≤ M) [Nonempty A] : (CM (n := n) (A := A) M).Nonempty := by
  refine ⟨fun _ _ => (Fintype.card A : ℝ)⁻¹, fun t a => by positivity, fun t => ?_,
    fun t a a' => ?_⟩
  · simp [Finset.card_univ]
  · have : 0 ≤ (Fintype.card A : ℝ)⁻¹ := by positivity
    nlinarith

lemma Phi_mem_simplex (E : Fin n → A → A → Prop) (hocc : AllOccur E) {ε : ℝ} (hε : 0 ≤ ε)
    {y : Dir n → A → ℝ} (hy : ∀ t a, 0 < y t a) [Nonempty A] :
    (∀ t a, 0 ≤ Phi E ε y t a) ∧ ∀ t, ∑ a, Phi E ε y t a = 1 := by
  refine ⟨fun t a => (Phi_pos E hocc hε hy t a).le, fun t => ?_⟩
  unfold Phi
  rw [← Finset.sum_div]
  exact div_self (sum_Phat_pos E hocc hε hy t).ne'

lemma Phi_mapsTo (E : Fin n → A → A → Prop) (hocc : AllOccur E) {ε : ℝ} (hε : 0 < ε)
    [Nonempty A] : Set.MapsTo (Phi E ε) (CM ((1 + ε) / ε)) (CM ((1 + ε) / ε)) := by
  intro y hy
  have hyp := pos_of_mem_CM hy
  obtain ⟨h0, h1⟩ := Phi_mem_simplex E hocc hε.le hyp
  refine ⟨h0, h1, fun t a a' => ?_⟩
  unfold Phi
  rw [mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (sum_Phat_pos E hocc hε.le hyp t).le
  unfold Phat
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have hp := (prodExcept_pos hyp t.inv b).le
  have hM : (1 + ε) / ε * ε = 1 + ε := div_mul_cancel₀ _ hε.ne'
  have h1 : ind E t a b + ε ≤ (1 + ε) / ε * (ind E t a' b + ε) := by
    have := ind_le_one E t a b
    have := ind_nonneg E t a' b
    have hMn : 0 ≤ (1 + ε) / ε := by positivity
    nlinarith
  calc (ind E t a b + ε) * prodExcept y t.inv b
      ≤ ((1 + ε) / ε * (ind E t a' b + ε)) * prodExcept y t.inv b :=
        mul_le_mul_of_nonneg_right h1 hp
    _ = _ := by ring

/-! ## Continuity -/

lemma continuous_Phat (E : Fin n → A → A → Prop) (t : Dir n) (a : A) :
    Continuous fun p : ℝ × (Dir n → A → ℝ) => Phat E p.1 p.2 t a := by
  unfold Phat prodExcept
  refine continuous_finsetSum _ fun b _ => ?_
  refine (continuous_const.add continuous_fst).mul ?_
  refine continuous_finsetProd _ fun t' _ => ?_
  exact (continuous_apply b).comp ((continuous_apply t').comp continuous_snd)

lemma continuousAt_Phi (E : Fin n → A → A → Prop) (p : ℝ × (Dir n → A → ℝ))
    (hp : ∀ t, ∑ a, Phat E p.1 p.2 t a ≠ 0) :
    ContinuousAt (fun q : ℝ × (Dir n → A → ℝ) => Phi E q.1 q.2) p := by
  refine continuousAt_pi.2 fun t => continuousAt_pi.2 fun a => ?_
  exact (continuous_Phat E t a).continuousAt.div
    (continuous_finsetSum _ fun a' _ => continuous_Phat E t a').continuousAt (hp t)

/-! ## Brouwer on message space -/

theorem brouwer_msg (hB : BrouwerFixedPoint) (K : Set (Dir n → A → ℝ)) (hK : IsCompact K)
    (hc : Convex ℝ K) (hne : K.Nonempty) (f : (Dir n → A → ℝ) → (Dir n → A → ℝ))
    (hf : ContinuousOn f K) (hmaps : Set.MapsTo f K K) : ∃ p ∈ K, f p = p := by
  let e := Fintype.equivFin (Dir n × A)
  let L : (Dir n → A → ℝ) →ₗ[ℝ] (Fin (Fintype.card (Dir n × A)) → ℝ) :=
    { toFun := fun v i => v (e.symm i).1 (e.symm i).2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let Linv : (Fin (Fintype.card (Dir n × A)) → ℝ) → (Dir n → A → ℝ) :=
    fun w t a => w (e (t, a))
  have hLinv : ∀ v, Linv (L v) = v := by
    intro v; funext t a; simp [L, Linv]
  have hLc : Continuous L := by
    show Continuous fun v : Dir n → A → ℝ => fun i => v (e.symm i).1 (e.symm i).2
    exact continuous_pi fun i => (continuous_apply _).comp (continuous_apply _)
  have hLinvc : Continuous Linv :=
    continuous_pi fun t => continuous_pi fun a => continuous_apply _
  have hmapsInv : Set.MapsTo Linv (L '' K) K := by
    rintro _ ⟨q, hq, rfl⟩; rw [hLinv]; exact hq
  obtain ⟨p, hp, hfp⟩ := hB _ (L '' K) (hK.image hLc) (hc.linear_image L) (hne.image _)
    (fun w => L (f (Linv w))) (hLc.comp_continuousOn (hf.comp hLinvc.continuousOn hmapsInv))
    (by rintro _ ⟨q, hq, rfl⟩; exact ⟨f q, hmaps hq, by show L (f q) = L (f (Linv (L q))); rw [hLinv]⟩)
  obtain ⟨q, hq, rfl⟩ := hp
  refine ⟨q, hq, ?_⟩
  have := congrArg Linv hfp
  simp only [hLinv] at this
  exact this

/-! ## Lemma C and the periodic points of SI graph subshifts -/

/-- **Lemma C.** A positive fixed point of the (unsoftened) tree recursion. -/
theorem exists_pos_fixedPoint (hB : BrouwerFixedPoint) (E : Fin n → A → A → Prop)
    (hocc : AllOccur E) {R : ℕ} (hSI : SIwith (GS E) R) [Nonempty A] :
    ∃ y : Dir n → A → ℝ, (∀ t a, 0 < y t a) ∧ Phi E 0 y = y := by
  -- the ε-independent constant
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 1 + ∑ t : Dir n, (Fintype.card (V (R + 1) t → A) : ℝ) :=
    ⟨_, rfl⟩
  have hKcard : ∀ t : Dir n, (Fintype.card (V (R + 1) t → A) : ℝ) ≤ K := by
    intro t
    have := Finset.single_le_sum (f := fun t : Dir n => (Fintype.card (V (R + 1) t → A) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ t)
    rw [hKdef]
    linarith
  -- Lemma B, normalised: iterates of positive families lie in `CM K`
  have hB' : ∀ ε, 0 ≤ ε → ∀ y : Dir n → A → ℝ, (∀ t a, 0 < y t a) →
      (Phi E ε)^[R + 1] y ∈ CM K := by
    intro ε hε y hy
    obtain ⟨c, hc, hk⟩ := iterate_Phi_eq E hocc hε hy R
    have hpos : ∀ k, ∀ t a, 0 < (Phi E ε)^[k] y t a := by
      intro k
      induction k with
      | zero => exact hy
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact Phi_pos E hocc hε ih
    have hsimp := Phi_mem_simplex E hocc hε (hpos R)
    rw [← Function.iterate_succ_apply' (Phi E ε)] at hsimp
    refine ⟨hsimp.1, hsimp.2, fun t a a' => ?_⟩
    rw [hk]
    have hr := iterate_ratio E hocc hSI hε (fun t a => (hy t a).le) t a a'
    have hnn := (iterate_pos E hocc hε hy (R + 1) t a').le
    calc c t * (Phat E ε)^[R + 1] y t a
        ≤ c t * ((Fintype.card (V (R + 1) t → A) : ℝ) * (Phat E ε)^[R + 1] y t a') :=
          mul_le_mul_of_nonneg_left hr (hc t).le
      _ ≤ c t * (K * (Phat E ε)^[R + 1] y t a') :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hKcard t) hnn) (hc t).le
      _ = K * (c t * (Phat E ε)^[R + 1] y t a') := by ring
  -- softened fixed points
  obtain ⟨εs, hεs, hεlim⟩ : ∃ εs : ℕ → ℝ, (∀ k, 0 < εs k) ∧ Tendsto εs atTop (𝓝 0) :=
    ⟨fun k => 1 / ((k : ℝ) + 1), fun k => by positivity, tendsto_one_div_add_atTop_nhds_zero_nat⟩
  have hfixε : ∀ k, ∃ y ∈ CM K, Phi E (εs k) y = y := by
    intro k
    have hM : 1 ≤ (1 + εs k) / εs k := by
      rw [le_div_iff₀ (hεs k)]; linarith
    obtain ⟨y, hy, hfy⟩ := brouwer_msg hB _ (isCompact_CM _) (convex_CM _) (nonempty_CM hM)
      (Phi E (εs k)) (fun y hy => (continuousAt_Phi E (εs k, y) (fun t =>
        (sum_Phat_pos E hocc (hεs k).le (pos_of_mem_CM hy) t).ne')).comp
          (continuous_const.prodMk continuous_id).continuousAt |>.continuousWithinAt)
      (Phi_mapsTo E hocc (hεs k))
    refine ⟨y, ?_, hfy⟩
    have := hB' (εs k) (hεs k).le y (pos_of_mem_CM hy)
    rwa [Function.iterate_fixed hfy] at this
  choose ys hys hfix using hfixε
  obtain ⟨ystar, hystar, φ, hφ, hlim⟩ := (isCompact_CM K).tendsto_subseq hys
  have hyspos := pos_of_mem_CM hystar
  refine ⟨ystar, hyspos, ?_⟩
  have hε0 : Tendsto (fun k => εs (φ k)) atTop (𝓝 0) :=
    hεlim.comp hφ.tendsto_atTop
  have hjoint : Tendsto (fun k => (εs (φ k), ys (φ k))) atTop (𝓝 (0, ystar)) :=
    hε0.prodMk_nhds hlim
  have hden : ∀ t, ∑ a, Phat E (0 : ℝ) ystar t a ≠ 0 := fun t =>
    (sum_Phat_pos E hocc le_rfl hyspos t).ne'
  have hcont : ContinuousAt (fun q : ℝ × (Dir n → A → ℝ) => Phi E q.1 q.2) ((0 : ℝ), ystar) :=
    continuousAt_Phi E ((0 : ℝ), ystar) hden
  have h1 := hcont.tendsto.comp hjoint
  have h2 : (fun q : ℝ × (Dir n → A → ℝ) => Phi E q.1 q.2) ∘ (fun k => (εs (φ k), ys (φ k))) =
      ys ∘ φ := by
    funext k; exact hfix (φ k)
  rw [h2] at h1
  exact tendsto_nhds_unique h1 hlim

/-- **Periodic points of SI graph subshifts** in which every letter occurs: every letter occurs
at the identity of a periodic point. -/
theorem graph_periodic (hB : BrouwerFixedPoint) (E : Fin n → A → A → Prop)
    (hocc : AllOccur E) {R : ℕ} (hSI : SIwith (GS E) R) (a0 : A) :
    ∃ x ∈ GS E, IsPeriodic x ∧ x 1 = a0 := by
  haveI : Nonempty A := ⟨a0⟩
  obtain ⟨y, hy, hfix⟩ := exists_pos_fixedPoint hB E hocc hSI
  exact periodic_of_fixedPoint E y hy hfix a0

end

end FreeSFT
