import FiniteSlotAnchor

/-!
# The compact subcomplex in every gap and in the full unselected kernel
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Set Assembly
open Placement.Linear (Model)
open Placement.Linear.Model Refinement FreeAbelianGroup
open ThinArray.Slit (Included)

variable {M : Model} {A : Action M} {E J W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {n : ℕ}

lemma Inner.exterior {x : Plot E n} (h : Inner U x) : Look Uᶜ x Plot.base := by
  obtain ⟨K,_,e,k⟩ := marked_base.mpr h
  exact k.mono (compl_subset_compl.mpr e)

namespace System

variable (D : System A E J) (H : J → AddSubgroup (FreeAbelianGroup W))
  [IsEmpty J]

lemma anchor_kernel (Q : Test (slotAction E)) (T : Test A)
    (h : ∀ x : Plot E n, Inner U x → Q.same x Plot.base)
    {z : (Interior.space U).A} (hz : z ∈ (Interior.space U).grade n) :
    (anchor M U).linear z ∈ (Q.product T).ker n := by
  apply map_of_span _ hz
  rintro _ ⟨x,rfl⟩
  rw [Map.linear_red,red]
  exact pair_gen (M:=slots E M) (R:=(Q.product T).same)
    ⟨h x.val x.property,(T.equiv _).refl _⟩

lemma core_fits (U : Set E) (P : Sector (slotAction E)) (Q : Test (slotAction E))
    (hp : ∀ {n}, ∀ x : Plot E n, Inner U x → P.fits x)
    (hq : ∀ {n}, ∀ x : Plot E n, Inner U x → Q.same x Plot.base) :
    Included (core W M U) (D.system H P Q) := by
  rintro k z hz
  have s := (core_iff.mp hz).2
  obtain ⟨x,hx,rfl⟩ := hz
  refine (D.mem H).mpr ⟨fun w => anchor_kernel Q _ hq (hx w),
    fun j => isEmptyElim j,fun w => anchor_kernel (Test.blind _) (Test.exactly A)
      (fun _ _ => True.intro) (hx w),?_⟩
  intro w
  exact span_mono (fun _ h => hp _ h.1) (s w)

lemma core_gap (F : Exterior U) :
    Included (core W M U) (D.position H F.toSector U) := by
  apply D.core_fits H
  · intro n x hx
    exact ⟨F.transfer ((Look.equiv _).symm hx.exterior) (F.base _),hx.gap⟩
  intro n x hx
  exact hx.exterior

lemma core_full (h : D.Allows U) : Included (core W M U) (D.full H U) := by
  let F := Exterior.seams U D.seam h.1
  apply D.core_fits H
  · intro n x hx
    exact F.transfer ((Look.equiv _).symm hx.exterior) (F.base _)
  intro n x hx
  exact marked_base.mpr hx

end System
end HaefligerThurston.FiniteSlot
