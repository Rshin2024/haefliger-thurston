import Range.MBase

/-! The one-vertex model on a chosen ambient support set. -/
noncomputable section
namespace HTRange
open FiniteOrderTools.Placement.Linear FiniteTransport Critical.Component

variable {n r j k m : ℕ} {U : Set (E n)}

def XObj.pull (x : XObj n r U k) (u : Fin (j+1) → Fin (k+1)) : XObj n r U j := by
  refine ⟨x.val.pull u,?_⟩
  obtain ⟨L,hL,hU,hx⟩ := x.property
  exact ⟨L,hL,hU,fun s => (hx (stdSimplex.map u s)).mul
    (hx (stdSimplex.map u (origin j))).inv⟩

theorem XObj.pull_base (u : Fin (j+1) → Fin (k+1)) :
    (xBase n r U k).pull u = xBase n r U j := by
  apply XObj.ext
  intro s
  change (1 : Equiv.Perm (E n)) * (1 : Equiv.Perm (E n))⁻¹ = 1
  simp

theorem XObj.pull_id (x : XObj n r U k) : x.pull id = x :=
  Subtype.ext x.val.pull_id

theorem XObj.pull_comp (x : XObj n r U k)
    (u : Fin (j+1) → Fin (k+1)) (v : Fin (m+1) → Fin (j+1)) :
    (x.pull u).pull v = x.pull (u ∘ v) :=
  Subtype.ext (x.val.pull_comp u v).symm

def X (n r : ℕ) (U : Set (E n)) : Model where
  obj := XObj n r U
  base := xBase n r U
  vertex := XObj.vertex
  pull := XObj.pull
  identity := XObj.pull_id
  base_pull := XObj.pull_base
  comp := XObj.pull_comp

end HTRange
