import FiniteDirect.Recovery
import FiniteDirect.ReadCutCover

/-!
# Reading original slots at the active cuts of a disk atlas

A point of the boundary may have many zero-weight vertices. A live
interior cut always selects a positive-weight vertex, and the strict
inequalities persist on a neighborhood of the point. On the original
realized cell the literal object and arrow readings then follow from
the matched string identities.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteDirect.Recovery
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms ReadCut Filter
open scoped Topology

variable {n m l k : ℕ}

lemma extend_realization (d : FramedCover n m (Edge k))
    (null : ∀ f : C(Edge k,Framed n), ∃ y, f.Homotopic (ContinuousMap.const _ y)) :
    ∃ f : C(Disk k,Framed n), ∀ x : Edge k, f x.val = d.realize x := by
  obtain ⟨y,h⟩ := null d.realize
  obtain ⟨H⟩ := h.symm
  exact Closed.Extension.exists_extension (x:=y) d.realize H.toContinuousMap
    H.apply_zero H.apply_one

namespace Extract
variable (d : FramedCover n m (Edge k)) (A : Family n (Disk k))
    (hb : ∀ x : Edge k, A.b x.val = (d.realize x).val.1)
    (hf : ∀ (x : Edge k) (t : ℝ) (a : IX m), At (d.w x) t a →
      (A.F x.val).M t = d.M a x)
    (R : Weighting A.b l)

include hb in
lemma cell (x : Edge k) {s : FramedString n m} (hs : d.Matches x s) :
    A.b x.val = (gamma (Model n)).cell (d.w x) s.str := by
  rw [hb x,d.realize_eq x s hs]
  exact s.point_fst (d.w x)

def slot (a : IX l) (x : Edge k) : IX m :=
  ReadCut.pick (d.w x) (R.r a)

include hb in
lemma at_slot (a : IX l) (x : Edge k) (hx : x.val ∈ (A.cover R).U a) :
    At (d.w x) (R.r a) (slot d A R a x) := by
  obtain ⟨s,hs⟩ := d.matched x
  change Live (gamma (Model n)) (R.r a) (A.b x.val) at hx
  rw [cell d A hb x hs] at hx
  change ∃ i, At (d.w x) (R.r a) i at hx
  obtain ⟨i,hi⟩ := hx
  rw [slot,pick_eq hi]
  exact hi

include hb in
lemma slot_active (a : IX l) (x : Edge k) (hx : x.val ∈ (A.cover R).U a) :
    x ∈ d.U (slot d A R a x) :=
  d.active x _ (at_pos (at_slot d A hb R a x hx)).ne'

include hb in
lemma slot_local (a : IX l) (x : Edge k) (hx : x.val ∈ (A.cover R).U a) :
    ∀ᶠ y in 𝓝 x, slot d A R a y = slot d A R a x := by
  have h := at_slot d A hb R a x hx
  have he : ∀ᶠ y in 𝓝 x, At (d.w y) (R.r a) (slot d A R a x) :=
    (d.w.continuous.tendsto x).eventually ((at_open _ _).eventually_mem h)
  exact he.mono fun _ hy => pick_eq hy

include hb in
lemma slot_value (a : IX l) (x : Edge k) (hx : x.val ∈ (A.cover R).U a) :
    (A.cover R).v a x.val = d.v (slot d A R a x) x := by
  obtain ⟨s,hs⟩ := d.matched x
  have ht := at_slot d A hb R a x hx
  change obj (Model n) (R.r a) (A.b x.val) = _
  rw [cell d A hb x hs]
  exact (obj_cell s.str ht).trans (hs.1 _ (at_pos ht).ne').1

include hb in
lemma slot_arrow (a b : IX l) (x : Edge k) (ha : x.val ∈ (A.cover R).U a)
    (he : x.val ∈ (A.cover R).U b) :
    (A.cover R).a a b x.val = d.a (slot d A R a x) (slot d A R b x) x := by
  obtain ⟨s,hs⟩ := d.matched x
  have h₁ := at_slot d A hb R a x ha
  have h₂ := at_slot d A hb R b x he
  change arrow (Model n) (R.r a) (R.r b) (A.b x.val) = _
  rw [cell d A hb x hs]
  exact (arrow_cell s.str h₁ h₂).trans (hs.2 _ _ (at_pos h₁).ne' (at_pos h₂).ne')

/-- Restrict the disk reading at every live cut, including those not
used by a positive disk weight at the particular boundary point. -/
def match_cover (hb : ∀ x : Edge k, A.b x.val = (d.realize x).val.1)
    (hf : ∀ (x : Edge k) (t : ℝ) (a : IX m), At (d.w x) t a →
      (A.F x.val).M t = d.M a x)
    (R : Weighting A.b l) : DiskMatch d (A.cover R) where
  pick := slot d A R
  active := slot_active d A hb R
  locally := slot_local d A hb R
  value := slot_value d A hb R
  frame a x h := hf x _ _ (at_slot d A hb R a x h)
  arrow := slot_arrow d A hb R

include hb hf in
theorem of_family :
    ∃ l, ∃ D : FramedCover n l (Disk k), Nonempty (DiskMatch d D) := by
  obtain ⟨l,⟨R⟩⟩ := finite_weights A.b
  exact ⟨l,A.cover R,⟨match_cover d A hb hf R⟩⟩

/-- Only the projection to the germ realization and the frames on
active cuts have to be recovered. Disk weights may be chosen afresh. -/
theorem of_frames (f : C(Disk k, Framed n))
    (e : ∀ x : Edge k, f x.val = d.realize x)
    (F : ∀ x : Disk k, Frame (normalBundle n (f x).val.1))
    (hM : ∀ t, ContinuousOn (fun x => (F x).M t)
      {x | Live (bar (FiniteGerms.GL (Model n))) t (normalBundle n (f x).val.1)})
    (hF : ∀ (x : Edge k) (t : ℝ) (a : IX m),
      At (d.w x) t a → (F x.val).M t = d.M a x) :
    ∃ l, ∃ D : FramedCover n l (Disk k), Nonempty (DiskMatch d D) := by
  let A : Family n (Disk k) :=
    ⟨⟨fun x => (f x).val.1, f.continuous.subtype_val.fst⟩,F,hM⟩
  have hb (x : Edge k) : A.b x.val = (d.realize x).val.1 :=
    congrArg (fun p : Framed n => p.val.1) (e x)
  exact of_family d A hb hF

end Extract
end FiniteDirect.Recovery
