import SlitCellSelectors
import FiniteSlotColumns
/-!
# The literal compact and selected-strip observations as finite-slot tail equations
-/
noncomputable section
namespace HaefligerThurston.Fourier.Slot
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ}
    {x y : Point n→Equiv.Perm (Space ι)}

namespace Rect
open ThinArray ThinArray.Slit
open Placement.Linear (Model)
open ThinArray.Sheet (E slab)

variable {I D J P K Q H O W : Type} [Fintype J] [DecidableEq J] [Fintype K]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {n p : ℕ} (R : Cells I K J)
  (B : H → Coordinates I (E D J P) (ℝ × Q)) (j : H)
  (a : Weight I) (L : I→J→ℝ) (f : O→J)


variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {w : Weight I} {X : Medium w F} {G : Type} [Group G]
    {x y : X.Plot n} {φ : X.val→*G}


def action (X : Medium w F) : FiniteSlot.Action X.model where
  sample x v := x.restrict v
  based v := Observations.Label.restrict_base v
  corner _ _ := rfl
  compose x v u := Observations.Label.restrict_comp x v u

lemma sample (e : (X.observations.project φ).f x=(X.observations.project φ).f y)
    (v : Fin (m+1)→Point n) :
    (X.observations.project φ).f ((action X).sample x v) =
      (X.observations.project φ).f ((action X).sample y v) := by
  have h := Medium.project_eq.mp e
  apply Medium.project_eq.mpr
  intro t
  change φ ((x.restrict v).val t) = φ ((y.restrict v).val t)
  rw [Observations.Label.restricted,Observations.Label.restricted,map_mul,map_mul,map_inv,map_inv,h,h]

lemma across {U V : Patch w F} (e : U.Smaller V) (t : Physical U.area x y) :
    Physical V.area x y := by
  obtain ⟨f,g,b,c,v,r,hr,h⟩ := t
  exact ⟨f,g,b,c,v,r,hr,h.mono (fun i p t z hz => p t z (fun a => hz (e _ _ hr _ a)))⟩

def compact (T : Layers w F H) (X : Medium w F) : FiniteSlot.Test (action X) where
  same x y := ∃ s, Physical (T.patch s).area x y
  equiv _ := by
    constructor
    · intro x;exact ⟨∅,((T.patch ∅).physical_pair x x).mpr rfl⟩
    · rintro x y ⟨s,h⟩
      exact ⟨s,((T.patch s).physical_pair y x).mpr (((T.patch s).physical_pair x y).mp h).symm⟩
    · rintro x y z ⟨s,h⟩ ⟨t,k⟩
      have u := across (T.mono (Finset.subset_union_left (s₁:=s) (s₂:=t))) h
      have v := across (T.mono (Finset.subset_union_right (s₁:=s) (s₂:=t))) k
      exact ⟨s∪t,(Patch.physical_pair _ _ _).mpr
        (((T.patch _).physical_pair _ _).mp u |>.trans
          (((T.patch _).physical_pair _ _).mp v))⟩
  sample := by
    rintro _ _ x y ⟨s,h⟩ v
    exact ⟨s,((T.patch s).physical_pair _ _).mpr (sample (((T.patch s).physical_pair x y).mp h) v)⟩

def sheet (X : Medium w F) (V : I→Set F) : FiniteSlot.Test (action X) where
  same := Physical (exterior w V)
  equiv _ := by
    constructor
    · intro x;exact (exterior_iff V x x).mpr rfl
    · exact fun h => (exterior_iff V _ _).mpr ((exterior_iff V _ _).mp h).symm
    · exact fun h k => (exterior_iff V _ _).mpr
        (((exterior_iff V _ _).mp h).trans ((exterior_iff V _ _).mp k))
  sample := fun h v => (exterior_iff V _ _).mpr (sample ((exterior_iff V _ _).mp h) v)

def equations : FiniteSlot.Equations (action (R.model a D P L)) O where
  compact := compact (R.layers B j a) _
  sheet k := sheet _ (fun i => slab D P (f k) (L i (f k)))

end Rect

end HaefligerThurston.Fourier.Slot
