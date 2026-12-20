import TelescopeIncidence
import CutVisible

/-! A locally finite matrix filling with a single prescribed source.
The grading counts the nonvertical degree of each generator. -/
noncomputable section
namespace HaefligerThurston
open Wall Paths Refinement Finsupp Telescope
variable {A M N I J B : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {W : Left L M} {U : Left L N} {p : ℕ}

structure DiagramFilling {A M : Type} [Ring A] [AddCommGroup M]
    {D : DGA A} {L : Shape D} (W : Left L M) (p : ℕ) where
  Index : Type
  h : Index → ℕ
  X : Matrix L h
  stage : Index → ℕ
  np : Nearby X stage 1
  keep : Index → Prop
  vis : Visible X keep
  root : Index
  bottom : h root = 0
  first : stage root = 0
  value : M
  pieces : ℕ → Index →₀ M
  fill : Filling stage (W.totalGrade h (p+1)) (W.run X) pieces (single root value)

namespace DiagramFilling
variable (R : DiagramFilling W p)

abbrev source := single R.root R.value

theorem cycle : W.d R.value = 0 := by
  have e := Cut.target_cycle R.np R.fill
  rw [W.run_single,R.bottom,Left.row_zero _ _ R.bottom,Refinement.sign_zero,
    map_zero,AddMonoidHom.zero_apply,add_zero,single_eq_zero] at e
  exact e

theorem degree : R.value ∈ W.grade p := by
  have e : R.source R.root ∈ W.slot R.h p R.root := Cut.target_grade R.fill _
  rw [source,single_eq_same,Left.slot,R.bottom,ite_eq_left (Nat.zero_le _),Nat.sub_zero] at e
  exact e

def cut [Fintype B] (P : Cut.Division W B) (b : B) : DiagramFilling W p where
  Index := Cut.Index B R.Index
  h := Cut.height R.h
  X := Cut.resolved R.X B
  stage := Cut.time R.stage
  np := Cut.cuts_nearby B R.np
  keep i := R.keep i.2
  vis := Cut.visible B R.vis
  root := ((b,[]),R.root)
  bottom := by simp [Cut.height,R.bottom]
  first := R.first
  value := R.value
  pieces := P.raisedSum b R.X p 1 R.pieces R.source
  fill := by
    have e := P.transfer b R.np R.fill
    rw [place_one] at e
    exact e

end DiagramFilling
end HaefligerThurston
