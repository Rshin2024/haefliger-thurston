import TransportFaces

/-! Exactness for the literal formula in TransportStatement.
The conclusion is a finite sum of genuine higher transports. -/
noncomputable section
namespace SmoothTransport
open HaefligerThurston
open AffinePlot (Admits Point Plot Param)
open scoped ContDiff Topology Classical
open Filter
variable {n k : ℕ}

open Finsupp

lemma smooth_present (z : AffinePlot.Chain (E n) k) : Smooth (present z) := by
  intro T h
  have a : mapDomain transport z T ≠ 0 := mem_support_iff.mp h
  obtain ⟨x,rfl⟩ := mem_range_of_mapDomain_ne_zero a
  exact valid x

lemma represent {z : Chain n k} (h : Smooth z) :
    ∃ c : AffinePlot.Chain (E n) k, present c = z := by
  let f : Data n k → Plot (E n) k :=
    fun T => if v : Valid T then v.plot else Plot.constant
  refine ⟨mapDomain f z,?_⟩
  change mapDomain transport (mapDomain f z) = z
  rw [←mapDomain_comp]
  refine Eq.trans (mapDomain_congr (g:=id) ?_) mapDomain_id
  intro T e
  rw [Function.comp_apply,show f T=(h T e).plot from dite_eq_left (h T e),transport_plot]
  rfl

theorem exactness : Statement := by
  intro n k hn z h e
  obtain ⟨v,rfl⟩ := represent h
  have cycle : AffinePlot.Stairs.differential k v = 0 := by
    apply faithful
    rw [natural,e,map_zero]
  obtain ⟨u,rfl⟩ := Paths.Audit.unnormalized n k hn v cycle
  exact ⟨_,smooth_present u,(natural u).symm⟩

theorem finite_filling (hn : k+1 ≤ n) (z : Chain n (k+1))
    (h : Smooth z) (e : boundary k z = 0) :
    ∃ b : Chain n (k+2), Smooth b ∧ boundary (k+1) b = z :=
  exactness n k hn z h e

end SmoothTransport
