import Peak.LPartition

/-!
# A uniform finite template for the masks

Only the actor count and the number of Jacobian bins enter the Lipschitz
bound. In particular the same template constant applies to every grid,
every band, and the empty actor type.
-/
noncomputable section
namespace Peak.Layer
open Set

private theorem mul_close {a b c d : ℝ} (hb : b ∈ Icc 0 1) (hc : c ∈ Icc 0 1) :
    |a*b-c*d| ≤ |a-c| + |b-d| := by
  rw [show a*b-c*d = (a-c)*b + c*(b-d) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hb.1, abs_of_nonneg hc.1]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) hb.2)
    (mul_le_of_le_one_left (abs_nonneg _) hc.2)

private theorem factors_mem {α : Type} {f : α → ℝ} (h : ∀ i, f i ∈ Icc 0 1)
    (s : Finset α) : (∏ i ∈ s, f i) ∈ Icc 0 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact ⟨mul_nonneg (h i).1 ih.1,
      (mul_le_of_le_one_left ih.1 (h i).2).trans ih.2⟩

private theorem factors_close {α : Type} {f g : α → ℝ} {D : ℝ}
    (hf : ∀ i, f i ∈ Icc 0 1) (hg : ∀ i, g i ∈ Icc 0 1)
    (h : ∀ i, |f i - g i| ≤ D) (s : Finset α) :
    |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ s.card * D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one]
    exact (mul_close (factors_mem hf s) (hg i)).trans
      ((add_le_add (h i) ih).trans_eq (by ring))

variable {ι : Type} [Fintype ι] {q J : ℕ}

private def readKey (e : ι ≃ Fin J) (l : Key ι q) (z : Features J) : ℝ :=
  value l (fun i => z.1 (e i)) (fun p => z.2.1 (e p.1,e p.2)) z.2.2

private theorem readKey_bound (e : ι ≃ Fin J) (l : Key ι q) (z : Features J) :
    |readKey e l z| ≤ 1 := by
  have h : readKey e l z ∈ Icc 0 1 := value_mem _ _ _ _
  exact (abs_of_nonneg h.1).trans_le h.2

private theorem readKey_close (e : ι ≃ Fin J) (l : Key ι q)
    {D : ℝ} (hD : 1 ≤ D)
    (h : ∀ j : Fin (q+1), ∀ x y : ℝ, |hat j.val x - hat j.val y| ≤ D*|x-y|)
    (z w : Features J) :
    |readKey e l z - readKey e l w| ≤
      (2 + (Fintype.card (ι × ι) : ℝ) + Fintype.card ι * D) * dist z w := by
  let P := fun (x : Features J) (p : ι × ι) => gate (l.1 p) (x.2.1 (e p.1,e p.2))
  let Q := fun (x : Features J) (i : ι) => hat (l.2 i).val (x.1 (e i))
  have hp (x : Features J) (p : ι × ι) : P x p ∈ Icc 0 1 := gate_mem _ _
  have hq (x : Features J) (i : ι) : Q x i ∈ Icc 0 1 := hat_mem _ _
  have hb (x : Features J) : base x.2.2 ∈ Icc 0 1 := clip_mem _
  have b : |base z.2.2 - base w.2.2| ≤ 2 * dist z w := by
    apply (clip_lip _ _).trans
    rw [sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
      ← Real.dist_eq,Prod.dist_eq,Prod.dist_eq]
    exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _))
      (by norm_num)
  have p (i : ι × ι) : |P z i - P w i| ≤ dist z w := by
    apply (gate_lip _ _ _).trans
    rw [← Real.dist_eq,Prod.dist_eq,Prod.dist_eq]
    exact (dist_le_pi_dist _ _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have a (i : ι) : |Q z i - Q w i| ≤ D * dist z w := by
    apply (h (l.2 i) _ _).trans
    rw [← Real.dist_eq,Prod.dist_eq]
    exact mul_le_mul_of_nonneg_left ((dist_le_pi_dist _ _ _).trans (le_max_left _ _))
      (zero_le_one.trans hD)
  have h₁ := factors_mem (hp w) Finset.univ
  have h₂ : base w.2.2 * ∏ i, P w i ∈ Icc 0 1 :=
    ⟨mul_nonneg (hb w).1 h₁.1,(mul_le_of_le_one_left h₁.1 (hb w).2).trans h₁.2⟩
  refine (mul_close (factors_mem (hq z) Finset.univ) h₂).trans ?_
  refine (add_le_add ((mul_close (factors_mem (hp z) Finset.univ) (hb w)).trans
    (add_le_add b (factors_close (hp z) (hp w) p Finset.univ)))
    (factors_close (hq z) (hq w) a Finset.univ)).trans_eq ?_
  rw [Finset.card_univ,Finset.card_univ]
  ring

/-- A single bound works uniformly over all grids and all actors with
the given control constant. The input coordinates use a fixed enumeration. -/
theorem template (d : Shape) (ι : Type) [Fintype ι] (q : ℕ) (C : ℝ) (hc : 1 ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {n : ℕ} (G : Grid d n) (f : ι → D d),
      (∀ i, ctrl C (f i)) → ∀ l : Key ι q, Form G K (Fintype.card ι) (mask G f l) := by
  obtain ⟨B,hB,h⟩ := hat_lip q
  let e := Fintype.equivFin ι
  let R := 2 + (Fintype.card (ι × ι) : ℝ) + Fintype.card ι * B
  have he : C ≤ max C R := le_max_left _ _
  have one := hc.trans he
  refine ⟨max C R,one,?_⟩
  intro n G f hf l
  refine ⟨fun j => f (e.symm j),readKey e l,?_,?_,?_,?_⟩
  · intro j
    exact ⟨(hf _).1.mono he he,(hf _).2.mono he he⟩
  · exact fun z => (readKey_bound e l z).trans one
  · exact fun z w => (readKey_close e l hB h z w).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  · intro k y
    simp only [mask,readKey,Equiv.symm_apply_apply]
    rfl

end Peak.Layer
