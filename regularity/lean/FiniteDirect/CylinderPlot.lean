import FiniteDirect.CylinderData

/-! Smooth parameter maps into a cylinder and induced motion data. -/
noncomputable section
namespace FiniteDirect.Recovery.Cylinder
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff unitInterval

variable [FiniteDirect.Regularity] {n k j : ℕ}

def Smooth (f : C(Δ j,X k)) : Prop :=
  ∃ F : Parameters j → Space k, ContDiff ℝ FiniteDirect.order F ∧
    ∀ x : Δ j, F x.val = coord (f x)

def data (T : X k × X k × Model n → Model n) (f : C(Δ j,X k)) : Data n j :=
  fun a b z => T (f a,f b,z)

def sideFace (c : Bool) (i : Fin (k+2)) : C(Δ k,X k) :=
  ⟨fun a => inc c (facePoint i a), (inc c).continuous.comp
    ((cover k).continuous.comp (continuous_const.prodMk continuous_id))⟩

end FiniteDirect.Recovery.Cylinder
