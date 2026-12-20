import FiniteDirect.RelationsData
import FiniteDirect.ReadCutCover

/-!
# Restriction of a board atlas to an original boundary chart

The cut parameters are chosen once on the board. At each marked sphere the
strict inequalities defining a live cut select a locally constant slot
of its original simplex. The object, frame, and transition arrow
are the original ones for those slots.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteDirect.Recovery.Relations
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms ReadCut Filter
open scoped Topology

variable {n m l k : ℕ} {J ι : Type} (B : Board J ι k)

namespace Extract
variable (c : ι) (d : FramedCover n m (Edge k)) (A : ReadCut.Family n (X B))
    (hb : ∀ x : Edge k, A.b (inc B c x) = (d.realize x).val.1)
    (R : Weighting A.b l)

include hb in
lemma cell (x : Edge k) {s : FramedString n m} (hs : d.Matches x s) :
    A.b (inc B c x) = (gamma (Model n)).cell (d.w x) s.str := by
  rw [hb x,d.realize_eq x s hs]
  exact s.point_fst (d.w x)

def slot (a : IX l) (x : Edge k) : IX m :=
  ReadCut.pick (d.w x) (R.r a)

include hb in
lemma at_slot (a : IX l) (x : Edge k) (hx : (inc B c x) ∈ (A.cover R).U a) :
    At (d.w x) (R.r a) (slot B d A R a x) := by
  obtain ⟨s,hs⟩ := d.matched x
  change Live (gamma (Model n)) (R.r a) (A.b (inc B c x)) at hx
  rw [cell B c d A hb x hs] at hx
  change ∃ i, At (d.w x) (R.r a) i at hx
  obtain ⟨i,hi⟩ := hx
  rw [slot,pick_eq hi]
  exact hi

include hb in
lemma slot_active (a : IX l) (x : Edge k) (hx : (inc B c x) ∈ (A.cover R).U a) :
    x ∈ d.U (slot B d A R a x) :=
  d.active x _ (at_pos (at_slot B c d A hb R a x hx)).ne'

include hb in
lemma slot_local (a : IX l) (x : Edge k) (hx : (inc B c x) ∈ (A.cover R).U a) :
    ∀ᶠ y in 𝓝 x, slot B d A R a y = slot B d A R a x := by
  have h := at_slot B c d A hb R a x hx
  have he : ∀ᶠ y in 𝓝 x, At (d.w y) (R.r a) (slot B d A R a x) :=
    (d.w.continuous.tendsto x).eventually ((at_open _ _).eventually_mem h)
  exact he.mono fun _ hy => pick_eq hy

include hb in
lemma slot_value (a : IX l) (x : Edge k) (hx : (inc B c x) ∈ (A.cover R).U a) :
    (A.cover R).v a (inc B c x) = d.v (slot B d A R a x) x := by
  obtain ⟨s,hs⟩ := d.matched x
  have ht := at_slot B c d A hb R a x hx
  change obj (Model n) (R.r a) (A.b (inc B c x)) = _
  rw [cell B c d A hb x hs]
  exact (obj_cell s.str ht).trans (hs.1 _ (at_pos ht).ne').1

include hb in
lemma slot_arrow (a b : IX l) (x : Edge k) (ha : (inc B c x) ∈ (A.cover R).U a)
    (he : (inc B c x) ∈ (A.cover R).U b) :
    (A.cover R).a a b (inc B c x) = d.a (slot B d A R a x) (slot B d A R b x) x := by
  obtain ⟨s,hs⟩ := d.matched x
  have h₁ := at_slot B c d A hb R a x ha
  have h₂ := at_slot B c d A hb R b x he
  change arrow (Model n) (R.r a) (R.r b) (A.b (inc B c x)) = _
  rw [cell B c d A hb x hs]
  exact (arrow_cell s.str h₁ h₂).trans (hs.2 _ _ (at_pos h₁).ne' (at_pos h₂).ne')

/-- Restrict the board reading at every live cut, including those not
used by a positive board weight at the particular boundary point. -/
def match_cover (hb : ∀ x : Edge k, A.b (inc B c x) = (d.realize x).val.1)
    (hf : ∀ (x : Edge k) (t : ℝ) (a : IX m), At (d.w x) t a →
      (A.F (inc B c x)).M t = d.M a x)
    (R : Weighting A.b l) : Match B c d (A.cover R) where
  pick := slot B d A R
  active := slot_active B c d A hb R
  locally := slot_local B c d A hb R
  value := slot_value B c d A hb R
  frame a x h := hf x _ _ (at_slot B c d A hb R a x h)
  arrow := slot_arrow B c d A hb R

/-- Choose one finite weighting after correcting all boundary frames.
Every marked sphere retains its own type of slots. -/
theorem of_frames {m : ι → ℕ} (d : ∀ c, FramedCover n (m c) (Edge k))
    (f : C(X B,Framed n))
    (e : ∀ c x, f (inc B c x) = (d c).realize x)
    (F : ∀ x : X B, Frame (normalBundle n (f x).val.1))
    (hM : ∀ t, ContinuousOn (fun x => (F x).M t)
      {x | Live (bar (FiniteGerms.GL (Model n))) t (normalBundle n (f x).val.1)})
    (hF : ∀ c (x : Edge k) (t : ℝ) (a : IX (m c)),
      At ((d c).w x) t a → (F (inc B c x)).M t = (d c).M a x) :
    ∃ l, ∃ D : FramedCover n l (X B), ∀ c, Nonempty (Match B c (d c) D) := by
  let A : ReadCut.Family n (X B) :=
    ⟨⟨fun x => (f x).val.1, f.continuous.subtype_val.fst⟩,F,hM⟩
  have hb (c : ι) (x : Edge k) : A.b (inc B c x) = ((d c).realize x).val.1 :=
    congrArg (fun p : Framed n => p.val.1) (e c x)
  obtain ⟨l,⟨R⟩⟩ := finite_weights A.b
  exact ⟨l,A.cover R,fun c => ⟨match_cover B c (d c) A (hb c) (hF c) R⟩⟩

end Extract
end FiniteDirect.Recovery.Relations

