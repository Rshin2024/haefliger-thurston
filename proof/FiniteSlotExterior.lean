import FiniteSlotSubspace

/-!
# Restrictions unaffected by the inner field

This class includes period identifications away from the open set
and any additional gaps strictly farther out.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement
open AffinePlot (Point corner bary)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m : ℕ} {U V S : Set E} {x y a b : Plot E n} {z : E}

lemma inner_base (U : Set E) : Inner U (Plot.base (n:=n)) :=
  ⟨∅,isCompact_empty,Set.empty_subset _,fun _ _ _ => rfl⟩

lemma outer_base (U : Set E) : Outer U (Plot.base (n:=n)) := fun _ _ _ => rfl

def innerRegion (U : Set E) : Sector (slotAction E) where
  fits := Inner U
  base _ := inner_base U
  sample h v := h.pull v

def see (S : Set E) : Test (slotAction E) where
  same := Look S
  equiv _ := Look.equiv S
  sample h v := fun z hz => sample_align (h z hz) v

structure Exterior (U : Set E) extends Sector (slotAction E) where
  transfer : ∀ {n} {x y : Plot E n}, Look Uᶜ x y → fits x → fits y

lemma fixed_transfer (e : Align x.val y.val z z) (h : ∀ t, x.val t z = z) :
    ∀ t, y.val t z = z := by
  intro t
  rw [trajectory_zero (u:=x) (v:=y) z (fun s => by rw [h];exact e),h]

lemma Gap.transfer (h : Gap V x) (e : Look Uᶜ x y) (s : IsCompact (closure U))
    (k : closure U ⊆ V) : Gap V y := by
  obtain ⟨K,hk,hs,q⟩ := h
  refine ⟨_,hk.union s,Set.union_subset hs k,?_⟩
  intro t z hz he
  have hz' : z ∉ U := fun h => he (Or.inr (subset_closure h))
  exact fixed_transfer (e z hz') (fun u => q u z hz (fun h => he (Or.inl h))) t

namespace Exterior

def all (U : Set E) : Exterior U where
  toSector := Sector.all _
  transfer _ _ := True.intro

def seams (U : Set E) (R : E → E → Prop) (s : ∀ x y, R x y → x ∉ U ∧ y ∉ U) :
    Exterior U where
  fits x := ∀ z t, R z t → Align x.val x.val z t
  base _ z t _ := by
    intro r
    refine ⟨Equiv.addLeft (z-t),Filter.Eventually.of_forall ?_⟩
    intro v
    change z + v.2 = z - t + (t + v.2)
    abel
  sample h v := fun z t hzt => sample_align (h z t hzt) v
  transfer e h := fun z t hzt =>
    ((e z (s z t hzt).1).symm.trans (h z t hzt)).trans (e t (s z t hzt).2)

variable (D : Exterior U)

def add (V : Set E) (s : IsCompact (closure U)) (k : closure U ⊆ V) : Exterior U where
  fits x := D.fits x ∧ Gap V x
  base n := ⟨D.base n,(inner_base V).gap⟩
  sample h v := ⟨D.sample h.1 v,h.2.pull v⟩
  transfer e h := ⟨D.transfer e h.1,h.2.transfer e s k⟩

def gapped : Sector (slotAction E) where
  fits x := D.fits x ∧ Gap U x
  base n := ⟨D.base n,(inner_base U).gap⟩
  sample h v := ⟨D.sample h.1 v,h.2.pull v⟩

def outer : Sector (slotAction E) where
  fits x := D.fits x ∧ Outer U x
  base n := ⟨D.base n,outer_base U⟩
  sample h v := ⟨D.sample h.1 v,h.2.pull v⟩

lemma put (h : Inner U x) (k : D.outer.fits y) : D.gapped.fits (join x y) :=
  ⟨D.transfer (fun _ hz => (near_outside h y hz).symm) k.1,join_gap h k.2⟩

variable [FiniteDimensional ℝ E]

lemma remove (hu : IsOpen U) (h : D.gapped.fits x) : D.outer.fits (h.2.second hu) := by
  refine ⟨D.transfer ?_ h.1,h.2.outer hu⟩
  intro z hz
  have e := near_outside (h.2.inner hu) (h.2.second hu) hz
  rwa [h.2.reconstruct] at e

end Exterior
end HaefligerThurston.FiniteSlot
