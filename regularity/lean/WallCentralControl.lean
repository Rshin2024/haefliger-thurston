import WallCentralKernel
import WallBalancedRate

/-! Geometric data for the central correction. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {Z B G I J : Type} [Monoid Z] [Monoid B] [Monoid G]
    {h : I → ℕ} {l : J → ℕ} {n m k p r q : ℕ}

namespace Coords
variable (C : Coords Z B G) {X : Matrix (shape Z) h} {s : Mark X}
    {A : Contraction s} {x : Col I Z} {y : Normal B} {z : Col I G}
open SplitColumns
variable {V : Type} [AddCommGroup V]

variable {S : Test I G} {D : Cluster B} {T : Test I Z} {w f : ℕ}

def axes (U : Set G) := (fun x => (C.split x).1) '' U
def rectangle (U : Set G) := C.split.symm '' (C.axes U ×ˢ (C.lower '' U))

structure AtVertex (C : Coords Z B G) (S : Test I G) (k : ℕ) (U : Set G) (a : B)
    (r : ℕ) (T : Test I Z) : Prop where
  labels : ∀ i, S.label k i → T.label 0 i
  returns : ∀ i, T.label r i → S.label (k+1) i
  center : ∃ W, T.cloud.good 0 W ∧ ∀ z ∈ C.axes U, z * C.anti a ∈ W
  restore : ∀ W, T.cloud.good r W → ∃ L, S.cloud.good (k+1) L ∧
    ∀ z ∈ W, ∀ b ∈ C.lower '' U, C.split.symm (z * C.ref a,b) ∈ L

structure Control (C : Coords Z B G) (A : Contraction s) (S : Test I G) (D : Cluster B)
    (p r w f : ℕ) : Prop where
  root : ∀ k, S.label k s.at0
  rows : S.rows (C.extendMatrix X) (p+1) f
  project : ∀ k U, S.cloud.good k U → ∃ W, D.good (k+1) W ∧ C.lower '' U ⊆ W
  section_ok : ∀ k U, D.good k U → ∀ a ∈ U,
    ∃ W, S.cloud.good (k+1) W ∧ C.sectionPoint a '' U ⊆ W
  hull : ∀ k U, S.cloud.good k U →
    ∃ W, S.cloud.good (k+1) W ∧ C.rectangle U ⊆ W
  focus : ∀ k U, S.cloud.good k U → ∀ a ∈ C.lower '' U,
    ∃ T : Test I Z, T.bounded A p r w ∧ C.AtVertex S k U a r T

end Coords
end HaefligerThurston.Wall.Tuples
