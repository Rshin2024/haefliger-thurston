import FirstOrder.MSlots
import FirstOrder.GTime
import TransportCore.WallTerms
import Mathlib.Algebra.BigOperators.Fin

/-!
# Projecting bounded lists of signed generators

Pad both signs separately by a base generator. Each position then gives a
single array on the product index. Uniform smallness is needed only off a
finite set of nonzero slots, since each array already decays in its rows.
-/

noncomputable section
namespace HTFirst
open Filter FiniteOrderTools.Placement.Linear FiniteOrderTools.Refinement.Tuples

/-- A term budget gives two lists of exactly that length, with the signs
absorbed by the choice of list. This works even for a zero budget. -/
theorem pad_terms {A L : Type} [AddCommGroup A] {P : L → Prop}
    {f : L → A} {b : L} (hb : P b) (he : f b = 0)
    {D : ℕ} {z : A} (hz : Terms (fun x => ∃ a, P a ∧ x = f a) D z) :
    ∃ u v : Fin D → L, (∀ j, P (u j) ∧ P (v j)) ∧
      z = ∑ j, (f (u j) - f (v j)) := by
  induction hz with
  | zero =>
    exact ⟨Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, by simp⟩
  | single h =>
    obtain ⟨a,ha,rfl⟩ := h
    exact ⟨fun _ => a, fun _ => b, fun _ => ⟨ha,hb⟩, by simp [he]⟩
  | neg _ ih =>
    obtain ⟨u,v,hp,hz⟩ := ih
    refine ⟨v,u,fun j => (hp j).symm,?_⟩
    rw [hz, ← Finset.sum_neg_distrib]
    simp only [neg_sub]
  | add _ _ ih₁ ih₂ =>
    obtain ⟨u,v,hp,hz⟩ := ih₁
    obtain ⟨u',v',hp',hz'⟩ := ih₂
    refine ⟨Fin.append u u',Fin.append v v',?_,?_⟩
    · intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa only [Fin.append_left] using hp i
      · simpa only [Fin.append_right] using hp' i
    · rw [hz,hz',Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
  | enlarge _ hle ih =>
    obtain ⟨u,v,hp,hz⟩ := ih
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hle
    let tail : Fin m → L := fun _ => b
    refine ⟨Fin.append u tail,Fin.append v tail,?_,?_⟩
    · intro j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa only [Fin.append_left] using hp i
      · simp only [Fin.append_right,tail]
        exact ⟨hb,hb⟩
    · rw [Fin.sum_univ_add]
      simpa only [Fin.append_left,Fin.append_right,sub_self,Finset.sum_const_zero,add_zero] using hz

variable {n k D : ℕ} {I T : Type}

/-- A column of slot arrays can be read simultaneously if each tolerance
fails to be uniform in the row index in only finitely many slots. -/
theorem decays_slots (a : T → Arr n I k)
    (ha : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in cofinite, ∀ i, Bound ((a t).val i) ε) :
    Decays (fun p : I × T => (a p.2).val p.1) := by
  intro ε hε
  have ht : {t | ¬ ∀ i, Bound ((a t).val i) ε}.Finite := ha ε hε
  change {p : I × T | ¬ Bound ((a p.2).val p.1) ε}.Finite
  apply Set.Finite.of_finite_fibers Prod.snd
  · apply ht.subset
    rintro _ ⟨⟨i,t⟩,hi,rfl⟩ h
    exact hi (h i)
  · intro t _
    have hrow : {i | ¬ Bound ((a t).val i) ε}.Finite := (a t).property ε hε
    apply (hrow.image (fun i => (i,t))).subset
    rintro ⟨i,t'⟩ ⟨hi,ht'⟩
    change t' = t at ht'
    subst t'
    exact ⟨i,hi,rfl⟩

theorem project_red (a : T → Arr n I k)
    (ha : Decays (fun p : I × T => (a p.2).val p.1)) :
    (fun t => Model.red (M := X n I) (a t)) ∈ (slots n I T).Q.chain k := by
  let b : Arr n (I × T) k := ⟨_,ha⟩
  refine ⟨Model.red (M := X n (I × T)) b, Model.red_mem _, ?_⟩
  funext t
  exact (read n I t).linear_red b

/-- The admissible labels can vary from slot to slot. No control of
labels witnessing a cancellation to zero is required. -/
theorem project_terms_of (w : T → (X n I).A) (P : T → Arr n I k → Prop)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in cofinite, w t ≠ 0 →
      ∀ a : Arr n I k, P t a → ∀ i, Bound (a.val i) ε)
    (hw : ∀ t, Terms (fun z => ∃ a : Arr n I k, P t a ∧ z = Model.red (M := X n I) a)
      D (w t)) : w ∈ (slots n I T).Q.chain k := by
  let r : Arr n I k → (X n I).A := fun a => Model.red (M := X n I) a
  let Q (t : T) (a : Arr n I k) := a = base n I k ∨ w t ≠ 0 ∧ P t a
  have pad (t : T) : ∃ u v : Fin D → Arr n I k, (∀ j, Q t (u j) ∧ Q t (v j)) ∧
      w t = ∑ j, (r (u j) - r (v j)) := by
    apply pad_terms (b := base n I k) (P := Q t) (f := r)
      (Or.inl rfl) (Model.red_base (X n I) k)
    by_cases ht : w t = 0
    · rw [ht]
      exact Terms.empty
    · apply (hw t).relax
      rintro z ⟨a,ha,rfl⟩
      exact ⟨a,Or.inr ⟨ht,ha⟩,rfl⟩
  choose u v hp he using pad
  have single (a : T → Arr n I k) (ha : ∀ t, Q t (a t)) :
      (fun t => r (a t)) ∈ (slots n I T).Q.chain k := by
    apply project_red
    apply decays_slots
    intro ε hε
    filter_upwards [hsmall ε hε] with t ht
    rcases ha t with e | ⟨hne,hp'⟩
    · rw [e]
      exact fun _ => idle_bound n k hε.le
    · exact ht hne _ hp'
  have e : w = ∑ j : Fin D, ((fun t => r (u t j)) - (fun t => r (v t j))) := by
    funext t
    rw [Finset.sum_apply]
    exact he t
  rw [e]
  exact AddSubgroup.sum_mem _ (fun j _ => AddSubgroup.sub_mem _
    (single (fun t => u t j) (fun t => (hp t j).1))
    (single (fun t => v t j) (fun t => (hp t j).2)))

/-- Uniform signed occurrence bounds and stages tending to infinity on
the nonzero slots suffice for projection. Stage zero is unrestricted. -/
theorem project_terms (w : T → (X n I).A) (i : T → ℕ)
    (hsmall : ∀ m : ℕ, {t | w t ≠ 0 ∧ i t ≤ m}.Finite)
    (hw : ∀ t, Terms (fun z => ∃ a : Arr n I k,
      Time.Size (i t) a ∧ z = Model.red (M := X n I) a) D (w t)) :
    w ∈ (slots n I T).Q.chain k := by
  refine project_terms_of w (fun t a => Time.Size (i t) a) ?_ hw
  intro ε hε
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one hε (show (1/2 : ℝ) < 1 by norm_num)
  have htail : ∀ᶠ t in cofinite, ¬(w t ≠ 0 ∧ i t ≤ m) :=
    Filter.eventually_cofinite.mpr (by simpa using hsmall m)
  filter_upwards [htail] with t ht
  intro hne a ha s u v x
  have hlt : m < i t := lt_of_not_ge (fun h => ht ⟨hne,h⟩)
  rcases ha with h | h
  · exact (Nat.ne_of_gt (Nat.zero_le m |>.trans_lt hlt) h).elim
  · exact (h s u v x).trans ((pow_le_pow_of_le_one (by norm_num)
      (by norm_num) hlt.le).trans hm.le)

end HTFirst
