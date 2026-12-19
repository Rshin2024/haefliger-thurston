import LiftFrame

/-!
# Joint continuity in the cut

For a live pair (z,r) one can choose two cuts bracketing r, still
strictly inside the same vertex interval. The existence of that common
vertex is an open condition on z. This gives a product neighborhood on
which the frame is independent of the moving cut.
-/
noncomputable section
namespace HaefligerThurston.Geometric
open scoped Topology unitInterval
open Hur ReadCut Filter Set

namespace LiftFrame

variable {m : ℕ} {a b r s : ℝ}

private def Band (D : Diagram) (a b : ℝ) (z : D.Space) : Prop :=
  Quot.lift (fun p : D.Pieces => ∃ i, At p.2.1 a i ∧ At p.2.1 b i)
    (by
      rintro _ _ h
      cases h with
      | face j t d =>
        apply propext
        constructor
        · rintro ⟨i,hi,ki⟩
          have e : i ≠ j := by
            intro e
            subst i
            have g := at_pos hi
            rw [insert_zero] at g
            exact lt_irrefl _ g
          obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq e
          exact ⟨k,(at_insert j).mp hi,(at_insert j).mp ki⟩
        · rintro ⟨k,hk,gk⟩
          exact ⟨j.succAbove k,(at_insert j).mpr hk,(at_insert j).mpr gk⟩) z

variable {D : Diagram} {z : D.Space}

private lemma band_open (D : Diagram) (a b : ℝ) :
    IsOpen {z | Band D a b z} := by
  apply open_cells D
  intro k
  apply isOpen_iff_mem_nhds.mpr
  rintro p ⟨i,hi,gi⟩
  have o := ((at_open a i).inter (at_open b i)).preimage (continuous_fst (Y := D.obj k))
  filter_upwards [o.mem_nhds (x:=p) ⟨hi,gi⟩] with q h using ⟨i,h⟩

private lemma band_around (h : Live D r z) :
    ∃ a b, Band D a b z ∧ r ∈ Ioo a b := by
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨k,t,d⟩ := p
    obtain ⟨i,hi⟩ := h
    obtain ⟨a,ha,ar⟩ := exists_between hi.1
    obtain ⟨b,rb,hb⟩ := exists_between hi.2
    exact ⟨a,b,⟨i,⟨ha,ar.trans hi.2⟩,hi.1.trans rb,hb⟩,ar,rb⟩

private lemma between {t : S m} {i : IX m} (h : At t a i) (g : At t b i)
    (hr : r ∈ Ioo a b) : At t r i := ⟨h.1.trans hr.1,hr.2.trans g.2⟩

private lemma band_live (h : Band D a b z) (hr : r ∈ Ioo a b) : Live D r z := by
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨i,hi,gi⟩ := h
    exact ⟨i,between hi gi hr⟩

lemma joint_open (D : Diagram) : IsOpen {p : D.Space × ℝ | Live D p.2 p.1} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨z,r⟩ (h : Live D r z)
  obtain ⟨a,b,k,t⟩ := band_around h
  filter_upwards [((band_open D a b).prod isOpen_Ioo).mem_nhds
    (x:=(z,r)) ⟨k,t⟩] with q hq using band_live hq.1 hq.2

private lemma same_frame {n : ℕ} {z : BGL n} (F : Frame z)
    (h : Band (bar (Geometric.GL (Model n))) a b z) (hr : r ∈ Ioo a b) (hs : s ∈ Ioo a b) :
    F.M r = F.M s := by
  have e := F.agrees (band_live h hr) (band_live h hs)
  have k : edge (Geometric.GL (Model n)) r s z = 1 := by
    clear e F
    induction z using Quot.ind with
    | mk p =>
      obtain ⟨m,t,d⟩ := p
      obtain ⟨i,hi,gi⟩ := h
      exact (edge_cell d (between hi gi hr) (between hi gi hs)).trans (d.property.identity i)
  rwa [k,one_mul] at e

end LiftFrame

open LiftFrame

lemma Frame.continuous_joint {n : ℕ} {X : Type} [TopologicalSpace X] {p : X → BGL n}
    (F : ∀ x, Frame (p x)) (hp : Continuous p)
    (hM : ∀ r, ContinuousOn (fun x => (F x).M r)
      {x | Live (bar (Geometric.GL (Model n))) r (p x)}) :
    ContinuousOn (fun q : X × ℝ => (F q.1).M q.2)
      {q | Live (bar (Geometric.GL (Model n))) q.2 (p q.1)} := by
  rintro ⟨x,r⟩ (h : active r (p x))
  obtain ⟨a,b,k,t⟩ := band_around h
  have c := (hM r).continuousAt ((active_open hp r).mem_nhds h)
  apply ContinuousAt.continuousWithinAt
  apply (c.comp continuousAt_fst).congr_of_eventuallyEq
  have u := (band_open (bar (Geometric.GL (Model n))) a b).preimage hp
  filter_upwards [(u.prod isOpen_Ioo).mem_nhds (x:=(x,r)) ⟨k,t⟩] with q hq
  exact same_frame (F q.1) hq.1 hq.2 t

/-- Framing on the entire open space of live pairs, with a homotopy over
the original map into the realization of the germ groupoid. -/
theorem can_frame_joint {n : ℕ} {X : Type} [MetricSpace X] [CompactSpace X]
    (f : C(X,Framed n)) :
    ∃ F : ∀ x, Frame (normalBundle n (f x).val.1),
      ∃ hM : ∀ r, ContinuousOn (fun x => (F x).M r)
        {x | Live (bar (Geometric.GL (Model n))) r (normalBundle n (f x).val.1)},
      ContinuousOn (fun q : X × ℝ => (F q.1).M q.2)
        {q | Live (bar (Geometric.GL (Model n))) q.2 (normalBundle n (f q.1).val.1)} ∧
      ∃ H : f.Homotopy ⟨fun x => (F x).point,
        Frame.continuous_point F f.continuous.subtype_val.fst hM⟩,
        ∀ (s : I) (x : X), (H (s,x)).val.1 = (f x).val.1 := by
  obtain ⟨F,hM,H⟩ := can_frame_over f
  exact ⟨F,hM,Frame.continuous_joint F
    ((normalBundle n).continuous.comp f.continuous.subtype_val.fst) hM,H⟩

end HaefligerThurston.Geometric
