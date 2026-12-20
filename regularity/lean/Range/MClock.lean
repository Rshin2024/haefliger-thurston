import Range.MClockSpan
import Range.MRetime
import Range.MErase

/-! # Active cycles with more marked blocks than edges bound -/

noncomputable section
namespace HTRange
open FiniteOrderTools.Placement.Linear FiniteTransport

private def markClocks (n r : ℕ) (M : Marks) (U : Set (E n)) :
    Clocks (Y n r M U) M.B where
  act x a b := YObj.retime x a b
  diag x a := YObj.retime_diag x a
  base a b := YObj.retime_base a b
  comp x a b a' b' := YObj.retime_comp x a b a' b'

/-- A p-simplex with independently separated parameter changes can
involve at most p nonconstant block clocks. The projection fixes the
original active cycle and annihilates its retimed representative. -/
theorem many_blocks {n r p : ℕ} {M : Marks} {U : Set (E n)}
    (ht : p < Fintype.card M.B) (z : (Y n r M U).A)
    (hz : z ∈ (Y n r M U).complex.cycles p) (ha : Active z) :
    z ∈ (Y n r M U).complex.bounds p := by
  let R := markClocks n r M U
  obtain ⟨w,_,hw,hb⟩ := R.process Finset.univ hz
  have hc : p < (Finset.univ : Finset M.B).card := by simpa using ht
  have hzero : P n r M U (allMarks M) w = 0 := by
    refine R.annihilate Finset.univ hc _ ?_ hw
    intro x a b i hi
    apply P_kill (mem_allMarks M i)
    rw [Model.Map.linear_red]
    exact congrArg (Model.red (M := Y n r M U))
      (erase_inactive (YObj.retime_constant x a b i hi))
  have h := P_bounds (allMarks M) hb
  rwa [map_sub, P_fix _ ha, hzero, sub_zero] at h

end HTRange
