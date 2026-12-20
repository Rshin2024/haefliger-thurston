import Range.MX
import Range.MAffine

/-! The marked model with independent rebasing of each coordinate. -/
noncomputable section
namespace HTRange
open FiniteOrderTools.Placement.Linear FiniteTransport

variable {n r j k m : ℕ} {U : Set (E n)} {M : Marks}

def YObj.pull (x : YObj n r M U k) (u : Fin (j+1) → Fin (k+1)) : YObj n r M U j :=
  x.reparam (stdSimplex.map u) (stdSimplex.continuous_map _)

theorem YObj.pull_base (u : Fin (j+1) → Fin (k+1)) :
    (yBase n r M U k).pull u = yBase n r M U j :=
  YObj.ext (XObj.pull_base u) (fun _ _ => XObj.pull_base u)

theorem YObj.pull_id (x : YObj n r M U k) : x.pull id = x :=
  YObj.ext x.base.pull_id (fun i l => (x.entry i l).pull_id)

theorem YObj.pull_comp (x : YObj n r M U k)
    (u : Fin (j+1) → Fin (k+1)) (v : Fin (m+1) → Fin (j+1)) :
    (x.pull u).pull v = x.pull (u ∘ v) :=
  YObj.ext (x.base.pull_comp u v) (fun i l => (x.entry i l).pull_comp u v)

def Y (n r : ℕ) (M : Marks) (U : Set (E n)) : Model where
  obj := YObj n r M U
  base := yBase n r M U
  vertex := YObj.vertex
  pull := YObj.pull
  identity := YObj.pull_id
  base_pull := YObj.pull_base
  comp := YObj.pull_comp

def Lower (n r p : ℕ) : Prop :=
  ∀ (M : Marks) (j : ℕ), j < p → Fill (Y n r M Set.univ) j

end HTRange
