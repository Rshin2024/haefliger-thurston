import FullSlotNormalized

/-!
# The actual inclusion of projected complexes realizes the same isomorphism
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set Assembly FreeAbelianGroup
open ThinArray.Slit (Included into)

variable {M : Model} {A : Action M} {I E B J V : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup V] {D : Full I E B J A}
  {n p : ℕ}

lemma detect_at_subdomain {X : Complex V} {P Q : Domain X} (e : Included P Q)
    (U : Masks X I) (h : P.Respects U) (k : Q.Respects U)
    (inj : Function.Injective ((into e).map n)) (d : (Q.masks U k).Detect n) :
    (P.masks U h).Detect n := by
  intro S z a b
  apply inj
  rw [map_zero]
  apply d S
  · rw [← mask_square e U h k,a,map_zero]
  rw [← mask_square e U h k,b,map_zero]

lemma Equations.observed_empty [IsEmpty J] (Q : Equations A J) :
    Q.observed = Q.compact.target := by
  apply domain_equal
  intro k z
  exact ⟨fun h => h.1,fun h => ⟨h,AddSubgroup.mem_iInf.mpr fun j => isEmptyElim j⟩⟩

namespace Splicing

variable {U : Splicing D} {Q : Equations D.action J} (h : U.Respects Q.compact)
  (g : ∀ j, U.Respects (Q.sheet j))

lemma signed_detect [IsEmpty J]
    (d : (Q.compact.target.masks U.masks h.target).Detect n) :
    (U.signedSlots Q h g).mask.Detect n := by
  have e : Included (Vertical.normalized Q) Q.observed := fun _ _ hz => hz.1
  apply detect_at_subdomain e U.masks (normalized_kept h g) (observed Q h g)
  · exact (Vertical.equivalence Q n).injective
  have gen (P : Domain D.model.complex) (e : P = Q.compact.target) (k : P.Respects U.masks) :
      (P.masks U.masks k).Detect n := by subst P;exact d
  exact gen _ Q.observed_empty _

variable {P R : Domain D.model.complex} (U : Splicing D)
  (e : Included P R) (k : P.Respects U.masks) (l : R.Respects U.masks)

def projectedIncl :
    ChainMap (U.slots P k).Q (U.slots R l).Q where
  f := AddMonoidHom.id _
  grade := by
    rintro m _ ⟨x,hx,rfl⟩
    exact ⟨x,e m hx,rfl⟩
  commute _ _ _ := rfl

lemma commute_project (z : P.C.H n) :
    (U.projectedIncl e k l).map n ((U.slots P k).project.map n z) =
      (U.slots R l).project.map n ((into e).map n z) := by
  obtain ⟨v,rfl⟩ := P.C.cls_surj n z
  rfl

lemma projected_bijective (c : Computes P R p) (hn : n ≤ p)
    (d : (P.masks U.masks k).Detect n) :
    Function.Bijective ((U.projectedIncl e k l).map n) := by
  have dr := c.detect hn U.masks k l d
  constructor
  · intro x y he
    obtain ⟨u,rfl⟩ := (U.slots P k).project_surjective n x
    obtain ⟨v,rfl⟩ := (U.slots P k).project_surjective n y
    have t := (U.commute_project e k l u).symm.trans (he.trans (U.commute_project e k l v))
    have eq := (c.compare _ hn).1 ((U.slots R l).project_injective _ dr t)
    exact congrArg ((U.slots P k).project.map n) eq
  intro z
  obtain ⟨v,rfl⟩ := (U.slots R l).project_surjective n z
  obtain ⟨x,rfl⟩ := (c.compare n hn).2 v
  exact ⟨_,U.commute_project e k l x⟩

end Splicing
end HaefligerThurston.FiniteSlot
