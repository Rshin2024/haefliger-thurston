import FirstOrder.LBridgeMovie
import FirstOrder.LPrism

/-!
# The endpoint action on reduced array homology

The homogeneous integral primitive from the strip prism works in every
degree and for any outer index type.
-/

noncomputable section
namespace HTFirst.Local

open FiniteOrderTools FiniteOrderTools.Placement.Linear

variable {n k p : ℕ} {I : Type}

def action (A : Actor n I) : Model.Map (X n I) (X n I) :=
  toModel (conjugate A)

@[simp] theorem action_f (A : Actor n I) (u : Arr n I k) : (action A).f u = act A u := rfl

theorem action_gen (A : Actor n I) (u : Arr n I k) :
    (action A).linear (Model.gen (M:=X n I) u) = Model.gen (M:=X n I) (act A u) :=
  Model.Map.linear_gen (action A) u

theorem action_red (A : Actor n I) (u : Arr n I k) :
    (action A).linear (Model.red (M:=X n I) u) = Model.red (M:=X n I) (act A u) :=
  Model.Map.linear_red (action A) u

/-- The difference between the actual conjugate and the original
cycle is an integral boundary in the reduced array model. -/
theorem act_homol (A : Actor n I) (z : (X n I).complex.cycles p) :
    (action A).linear z.val - z.val ∈ (X n I).complex.bounds p :=
  strip_identity (conjugate A) (fun v hv => prism A v hv) z

theorem act_class (A : Actor n I) (z : (X n I).complex.cycles p) :
    (X n I).complex.cls p ((action A).chain.cyc p z) = (X n I).complex.cls p z :=
  ((X n I).complex.cls_eq p _ _).mpr (act_homol A z)

theorem act_id (A : Actor n I) (z : (X n I).complex.H p) :
    (action A).chain.map p z = z := by
  obtain ⟨v,rfl⟩ := (X n I).complex.cls_surj p z
  exact act_class A v

end HTFirst.Local
