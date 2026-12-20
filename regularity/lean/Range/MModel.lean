import Range.MY

/-! # Marked plots with the exterior base erased -/
noncomputable section
namespace HTRange
open FiniteOrderTools.Placement.Linear FiniteTransport

variable {n r j k m : ℕ} {U : Set (E n)} {M : Marks}

theorem YObj.Same.pull {x y : YObj n r M U k} (h : x.Same y)
    (u : Fin (j+1) → Fin (k+1)) : (x.pull u).Same (y.pull u) :=
  h.reparam (stdSimplex.map u) (stdSimplex.continuous_map _)

def ZObj.pull (x : ZObj n r M U k) (u : Fin (j+1) → Fin (k+1)) : ZObj n r M U j :=
  Quotient.map (fun y => YObj.pull y u) (fun _ _ h => YObj.Same.pull h u) x

theorem YObj.pull_cls (x : YObj n r M U k) (u : Fin (j+1) → Fin (k+1)) :
    x.cls.pull u = (x.pull u).cls := rfl

theorem ZObj.pull_base (u : Fin (j+1) → Fin (k+1)) :
    (zBase n r M U k).pull u = zBase n r M U j :=
  congrArg YObj.cls (YObj.pull_base u)

theorem ZObj.pull_id (x : ZObj n r M U k) : x.pull id = x := by
  induction x using Quotient.inductionOn with
  | _ y => exact congrArg YObj.cls y.pull_id

theorem ZObj.pull_comp (x : ZObj n r M U k)
    (u : Fin (j+1) → Fin (k+1)) (v : Fin (m+1) → Fin (j+1)) :
    (x.pull u).pull v = x.pull (u ∘ v) := by
  induction x using Quotient.inductionOn with
  | _ y => exact congrArg YObj.cls (y.pull_comp u v)

def Z (n r : ℕ) (M : Marks) (U : Set (E n)) : Model where
  obj := ZObj n r M U
  base := zBase n r M U
  vertex := ZObj.vertex
  pull := ZObj.pull
  identity := ZObj.pull_id
  base_pull := ZObj.pull_base
  comp := ZObj.pull_comp

def q (n r : ℕ) (M : Marks) (U : Set (E n)) :
    Model.Map (Y n r M U) (Z n r M U) where
  f := YObj.cls
  based _ := rfl
  pull _ _ := rfl

/-- The geometric step takes an absolute cycle and fills its projection. -/
def Kill (n r p : ℕ) (M : Marks) : Prop :=
  ∀ z ∈ (Y n r M Set.univ).complex.cycles p,
    (q n r M Set.univ).linear z ∈ (Z n r M Set.univ).complex.bounds p

end HTRange
