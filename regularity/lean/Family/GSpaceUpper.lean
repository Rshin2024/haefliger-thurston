import FiniteDirect.ReadCutGerm
import Disproof.GStrataAlign
import Disproof.GStrataCard
import Family.GArrowCard
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! # A continuum bound for framed germ spaces in all finite dimensions

A rational cut in a positive-weight interval records the interval's left
endpoint and length. Two such cuts also read an arrow. Together these
partial continuous observations determine a point in the fat realization.
The resulting bound covers every homotopy degree, including degree zero.
-/
noncomputable section
namespace HTFamily.G
open FiniteOrderTools FiniteGerms ReadCut
open Hur (S Rim insert)
open Cardinal TopologicalSpace
open scoped Topology unitInterval Classical

namespace Slots
variable [FiniteDirect.Regularity]
variable {D : Diagram} {Y : Type} [TopologicalSpace Y] {k : ℕ}

private def observe (r : ℝ) (t : S k) : ℝ × ℝ :=
  if ∃ i, At t r i then (left t (pick t r), t.val (pick t r)) else 0

omit [FiniteDirect.Regularity] in
private lemma observe_at {r : ℝ} {t : S k} {i : IX k} (h : At t r i) :
    observe r t = (left t i,t.val i) := by
  rw [observe,ite_eq_left (show ∃ j, At t r j from ⟨i,h⟩),pick_eq h]

omit [FiniteDirect.Regularity] in
private lemma observe_face (r : ℝ) (p : IX (k+1)) (t : S k) :
    observe r (insert p t) = observe r t := by
  by_cases hr : ∃ i, At t r i
  · obtain ⟨i,h⟩ := hr
    rw [observe_at ((at_insert p).mpr h),observe_at h,left_insert,Hur.insert_other]
  · simp only [observe,exists_insert,ite_eq_right hr]

private def width (D : Diagram) (r : ℚ) : D.Space → ℝ × ℝ :=
  Quot.lift (fun p : D.Pieces => observe r p.2.1)
    (by rintro _ _ h; cases h; exact observe_face _ _ _)

omit [FiniteDirect.Regularity] in
private lemma width_cell (a : D.obj k) {t : S k} {r : ℚ} {i : IX k} (h : At t r i) :
    width D r (D.cell t a) = (left t i,t.val i) :=
  observe_at h

omit [FiniteDirect.Regularity] in
private lemma width_cont (D : Diagram) (r : ℚ) :
    ContinuousOn (width D r) {z | Live D r z} := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  apply continuousAt_cells (isOpen_live D r) _ hz
  rintro k p ⟨i,h⟩
  have hc : Continuous (fun q : S k × D.obj k => (left q.1 i,q.1.val i)) :=
    ((continuous_left i).comp continuous_fst).prodMk
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
  apply hc.continuousAt.congr_of_eventuallyEq
  have ho := (at_open r i).preimage (continuous_fst (Y := D.obj k))
  filter_upwards [ho.mem_nhds (x := p) h] with q hq
  exact width_cell q.2 hq

omit [FiniteDirect.Regularity] in
private lemma positive_cell (D : Diagram) (z : D.Space) :
    ∃ (k : ℕ) (t : S k) (a : D.obj k), ¬ Rim t ∧ z = D.cell t a := by
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨k,t,a⟩ := p
    change ∃ (m : ℕ) (u : S m) (b : D.obj m), ¬ Rim u ∧ D.cell t a = D.cell u b
    induction k with
    | zero => exact ⟨0,t,a,Hur.rim_empty t,rfl⟩
    | succ k ih =>
      by_cases ht : Rim t
      · obtain ⟨i,u,rfl⟩ := Hur.rim_insert ht
        rw [Diagram.cell_glue]
        exact ih u _
      exact ⟨k+1,t,a,ht,rfl⟩

omit [FiniteDirect.Regularity] in
private lemma match_slots {m : ℕ} {t : S k} {u : S m} (a : D.obj k) (b : D.obj m)
    (hl : ∀ r : ℚ, Live D r (D.cell t a) → Live D r (D.cell u b))
    (hw : ∀ r : ℚ, Live D r (D.cell t a) →
      width D r (D.cell t a) = width D r (D.cell u b)) :
    ∀ r : ℚ, ∀ i : IX k, At t r i →
      ∃ j : IX m, At u r j ∧ (left t i,t.val i) = (left u j,u.val j) := by
  intro r i hi
  have ha := at_live hi D a
  obtain ⟨j,hj⟩ := hl r ha
  exact ⟨j,hj,(width_cell a hi).symm.trans ((hw r ha).trans (width_cell b hj))⟩

omit [FiniteDirect.Regularity] in
private lemma separate (P : ReadCut.Pair D Y)
    (det : ∀ k (a b : D.obj k), (∀ i j, P.get k a i j = P.get k b i j) → a = b)
    (z w : D.Space) (hl : ∀ r : ℚ, Live D r z ↔ Live D r w)
    (hw : ∀ r : ℚ, Live D r z → width D r z = width D r w)
    (he : ∀ r s : ℚ, Live D r z → Live D s z → P.eval r s z = P.eval r s w) :
    z = w := by
  obtain ⟨k,t,a,ht,rfl⟩ := positive_cell D z
  obtain ⟨m,u,b,hu,rfl⟩ := positive_cell D w
  have align := HTNegative.Reverse.align_weights ht hu
    (match_slots a b (fun r => (hl r).mp) hw)
    (match_slots b a (fun r => (hl r).mpr) (fun r h => (hw r ((hl r).mpr h)).symm))
  cases align
  apply congrArg (D.cell t)
  apply det
  intro i j
  have avail (l : IX k) : ∃ r : ℚ, At t r l := by
    have hpos : 0 < t.val l := lt_of_le_of_ne (t.property.1 l) (fun h => ht ⟨l,h.symm⟩)
    exact exists_rat_btwn (lt_add_of_pos_right (left t l) hpos)
  obtain ⟨r,hr⟩ := avail i
  obtain ⟨s,hs⟩ := avail j
  exact (P.eval_cell a hr hs).symm.trans
    ((he r s (at_live hr D a) (at_live hs D a)).trans (P.eval_cell b hr hs))

omit [FiniteDirect.Regularity] in
private lemma realization_card (X : Type) [TopologicalSpace X] [SecondCountableTopology X]
    (P : ReadCut.Pair D Y)
    (det : ∀ k (a b : D.obj k), (∀ i j, P.get k a i j = P.get k b i j) → a = b)
    (small : ∀ (T : Type) [TopologicalSpace T] [SecondCountableTopology T],
      #(C(T,Y)) ≤ #(ℕ → Bool)) :
    #(C(X,D.Space)) ≤ #(ℕ → Bool) :=
  HTNegative.Reverse.cuts_card (fun r : ℚ => {z | Live D r z}) (fun r => isOpen_live D r)
    (width D) (fun r s => P.eval r s) (width_cont D)
    (fun _ _ _ h => (P.continuous h.1 h.2).continuousWithinAt)
    (separate P det) small

variable (n : ℕ)

omit [FiniteDirect.Regularity] in
private lemma matrix_card (T : Type) [TopologicalSpace T] [SecondCountableTopology T] :
    #(C(T,FiniteGerms.GL (Model n))) ≤ #(ℕ → Bool) := by
  let read : C(T,FiniteGerms.GL (Model n)) → C(T × Model n,Model n) :=
    fun f => ⟨fun p => (f p.1).val p.2,
      (Units.continuous_val.comp (f.continuous.comp continuous_fst)).clm_apply continuous_snd⟩
  refine le_trans (mk_le_of_injective (f := read) ?_) (HTNegative.Reverse.t2_card (T × Model n) (Model n))
  intro f g h
  apply ContinuousMap.ext
  intro t
  apply Units.ext
  apply ContinuousLinearMap.ext
  intro v
  exact ContinuousMap.congr_fun h (t,v)

omit [FiniteDirect.Regularity] in
private lemma linear_card (X : Type) [TopologicalSpace X] [SecondCountableTopology X] :
    #(C(X,BGL n)) ≤ #(ℕ → Bool) := by
  refine realization_card X (groupPair (FiniteGerms.GL (Model n))) ?_ (matrix_card n)
  intro j a b h
  exact Subtype.ext (funext fun i => funext fun j => h i j)

private lemma germ_card (X : Type) [TopologicalSpace X]
    [SecondCountableTopology X] : #(C(X,BGamma n)) ≤ #(ℕ → Bool) := by
  refine realization_card X (germPair (Model n)) ?_ (HTFamily.Reverse.arrow_card n)
  intro j a b h
  apply Subtype.ext
  refine Prod.ext (funext fun i => ?_) (funext fun i => funext fun j => h i j)
  exact (a.property.source i i).symm.trans
    ((congrArg src (h i i)).trans (b.property.source i i))

theorem framed_maps_card (X : Type) [TopologicalSpace X]
    [SecondCountableTopology X] : #(C(X,Framed n)) ≤ #(ℕ → Bool) := by
  let data : C(X,Framed n) → C(X,BGamma n) × C(X × I,BGL n) := fun f =>
    (⟨fun x => (f x).val.1, f.continuous.subtype_val.fst⟩,
     ⟨fun p => (f p.1).val.2 p.2,
      (f.continuous.subtype_val.snd.comp continuous_fst).eval continuous_snd⟩)
  have hdata : Function.Injective data := by
    intro f g h
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    exact Prod.ext (ContinuousMap.congr_fun (congrArg Prod.fst h) x)
      (ContinuousMap.ext fun t => ContinuousMap.congr_fun (congrArg Prod.snd h) (x,t))
  refine (mk_le_of_injective hdata).trans ?_
  rw [mk_prod,lift_id,lift_id]
  exact (mul_le_mul' (germ_card n X) (linear_card n (X × I))).trans_eq
    (mul_eq_self (aleph0_le_mk _))

end Slots

theorem upper (n k : ℕ) [FiniteDirect.Regularity] (y : FiniteOrderTools.FiniteGerms.Framed n) :
    Cardinal.mk (π_ k (FiniteOrderTools.FiniteGerms.Framed n) y) ≤ 2 ^ Cardinal.aleph0 := by
  have hq : #(π_ k (Framed n) y) ≤ #(↥(GenLoop (Fin k) (Framed n) y)) := mk_quotient_le
  have hs : #(↥(GenLoop (Fin k) (Framed n) y)) ≤ #(C((Fin k → I),Framed n)) :=
    mk_le_of_injective (f := fun z : GenLoop (Fin k) (Framed n) y => z.val) Subtype.val_injective
  refine hq.trans (hs.trans ((Slots.framed_maps_card n _).trans_eq ?_))
  rw [mk_arrow,mk_bool,mk_nat,lift_id,lift_id]

end HTFamily.G
