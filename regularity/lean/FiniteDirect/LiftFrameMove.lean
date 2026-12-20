import FiniteDirect.Order
import FiniteDirect.LiftFrameCone

/-!
# Transport continuous frame data by a step in one cut

The two maps must lie in the same cut where motion takes place.
Elsewhere it suffices to have local equality. At points where the
base does not move the prescribed frame on every live cut is preserved.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.LiftFrame
open scoped Topology Classical
open ReadCut Filter

variable {n : ℕ} {X : Type} [TopologicalSpace X]

abbrev active (r : ℝ) (z : BGL n) := Live (bar (FiniteGerms.GL (Model n))) r z

def Ready (A : Set X) (p : X → BGL n) : Prop :=
  ∃ F : ∀ x, Frame (p x),
    (∀ r, ContinuousOn (fun x => (F x).M r) {x | active r (p x)}) ∧
    ∀ x ∈ A, ∀ r, active r (p x) → (F x).M r = 1

variable {p q : X → BGL n} {A : Set X} {r : ℝ}

omit [FiniteDirect.Regularity] in
lemma active_open (hp : Continuous p) (r : ℝ) :
    IsOpen {x | active r (p x)} := (isOpen_live _ _).preimage hp

omit [FiniteDirect.Regularity] in
lemma Ready.start (A : Set X) (h : ∀ x, p x = vertex n) : Ready A p := by
  have e : p = fun _ => vertex n := funext h
  rw [e]
  have u {r s : ℝ} (hr : active r (vertex n)) (hs : active s (vertex n)) :
      edge (FiniteGerms.GL (Model n)) r s (vertex n) = 1 := by
    obtain ⟨i,hi⟩ := hr
    obtain ⟨j,hj⟩ := hs
    exact edge_cell (neutral (FiniteGerms.GL (Model n)) 0) hi hj
  exact ⟨fun _ => ⟨fun _ => 1,fun hr hs => (mul_one _).trans (u hr hs)⟩,
    fun _ => continuousOn_const,fun _ _ _ _ => rfl⟩

/-- An update is expressed by the same frame in the common live chart. -/
def update {p q : BGL n} (F : Frame p) (r : ℝ)
    (u : (active r p ∧ active r q) ∨ p = q) : Frame q where
  M s := if active r p ∧ active r q then
      edge (FiniteGerms.GL (Model n)) r s q * F.M r else F.M s
  agrees := by
    intro s t hs ht
    by_cases h : active r p ∧ active r q
    · rw [ite_eq_left h,ite_eq_left h,←mul_assoc,←edge_mul h.2 hs ht]
    rw [ite_eq_right h,ite_eq_right h]
    obtain rfl := u.resolve_left h
    exact F.agrees hs ht

omit [FiniteDirect.Regularity] in
lemma update_same {p q : BGL n} (F : Frame p) (r : ℝ)
    (u : (active r p ∧ active r q) ∨ p = q) (e : p=q) {s : ℝ} (h : active s q) :
    (update F r u).M s = F.M s := by
  subst q
  unfold update
  dsimp only
  split
  · rename_i a
    exact F.agrees a.1 h
  rfl

omit [FiniteDirect.Regularity] in
lemma Ready.move (h : Ready A p) (hp : Continuous p) (hq : Continuous q)
    (d : ∀ x, (active r (p x) ∧ active r (q x)) ∨ p =ᶠ[𝓝 x] q)
    (fixed : ∀ x ∈ A, p x = q x) : Ready A q := by
  obtain ⟨F,H,e⟩ := h
  have u (x) : (active r (p x) ∧ active r (q x)) ∨ p x = q x :=
    (d x).imp_right fun v => v.self_of_nhds
  refine ⟨fun x => update (F x) r (u x),?_,?_⟩
  · intro s x hs
    apply ContinuousAt.continuousWithinAt
    rcases d x with b|c
    · have a := (active_open hp r).mem_nhds (x := x) b.1
      have k := (active_open hq r).mem_nhds (x := x) b.2
      have w := (edge_continuous b.2 hs).comp hq.continuousAt
      apply (w.mul ((H r).continuousAt a)).congr_of_eventuallyEq
      filter_upwards [a,k] with y hy ky
      exact ite_eq_left (show active r (p y) ∧ active r (q y) from ⟨hy,ky⟩)
    · have b : active s (p x) := c.self_of_nhds.symm ▸ (show active s (q x) from hs)
      apply ((H s).continuousAt ((active_open hp s).mem_nhds b)).congr_of_eventuallyEq
      filter_upwards [c,(active_open hq s).mem_nhds hs] with y hy ky
      exact update_same (F y) r (u y) hy ky
  · intro x hx s hs
    exact (update_same (F x) r (u x) (fixed x hx) hs).trans
      (e x hx s ((fixed x hx).symm ▸ hs))

end FiniteOrderTools.FiniteGerms.LiftFrame
