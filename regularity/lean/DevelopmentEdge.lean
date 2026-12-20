import DevelopmentZero

/-! Every horizontal edge sends top cycles to top cycles with
exactly the same value before the change of station addresses. -/
noncomputable section
namespace HaefligerThurston.Development.Shift
open Smooth Fourier AffinePlot
open Refinement Refinement.Tuples
open Fourier.Vertical
open scoped Classical Diagram
open Placement.Linear.Model
open Development.Finite (space)
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {X Y : Stage ι I} {Z : Stage ι J} {n m r : ℕ}
    {a : ThinArray.Weight I} (u : Actor a X Y r)

open HaefligerThurston.Vertical
open Receipt.Edge (main applyAll execute_eval)
variable (g : Actor a X Y 0)

open Receipt
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {p : ℕ} (P : Prior ι I F (p+1)) (e : Space ι ≃L[ℝ] ℝ × F)

lemma closed {z : I → (space ι).A} (h : z ∈ (X.signedSlots a).Q.cycles n) :
    g.along z ∈ (Y.signedSlots a).Q.cycles n := by
  have k := g.along_signed h.1
  rw [zero_add] at k
  refine ⟨k,?_⟩
  rw [zero_action g (show z ∈ (X.signedSlots a).Q.chain n from h.1)]
  have c : Edge.Relative g := fun _ _ v => g.compact v _ _
  exact ((Edge.compact g c).onCycles n ((inclusion X a).onCycles n h)).2

theorem edge (h : u.Placement) (d : r = 0) (z : (X.signedSlots a).Q.cycles (p+1)) :
    ∃ y : (Y.signedSlots a).Q.cycles (p+1), y.val = u.along z.val ∧
      Receipt.signed P Y a e ((Y.signedSlots a).Q.cls (p+1) y) =
      Receipt.signed P X a e ((X.signedSlots a).Q.cls (p+1) z) := by
  subst r
  exact ⟨⟨_,closed u z.property⟩,rfl,
    Edge.signed_invariance u P e h z _ (zero_action u z.property.1)⟩

end HaefligerThurston.Development.Shift
