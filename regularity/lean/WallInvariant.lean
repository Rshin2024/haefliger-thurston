import WallRestricted

/-! The same transferred matrix respects every common translation
restriction, even on chains satisfying no smallness test. -/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall Wall.Tuples
open HaefligerThurston.Refinement.Tuples
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n m N p r k M : ℕ}

open AffinePlot.Sheets
variable {G : Type} [Monoid G] {l q : ℕ}


theorem invariant_item (s : Schedule ι H N) (π : Projection ι G) (S : Set (Space ι))
    {z : (formalResolution ι H N).index →₀ Normal G}
    (u : (formalResolution ι H N).regularItem π S n z) :
    let U := formalResolution ι H N
    (U.actual π s.t).d z ∈ U.restricted π S (n-1) ∧
    (U.actualFill π s.t).value n z ∈ U.restricted π S (n+1) := by
  obtain ⟨w,a,b,c⟩ := switch s S
  subst S
  obtain ⟨k,t⟩ := restrict_input (M:=⌈H.val⌉₊) w π c (Nat.lt_succ_self n) u
  let U := formalResolution ι H N
  obtain ⟨g,h⟩ := linear_transfer (w.flow_graph π) (w.log_graph π)
    (U.row_bound w (n+1) (Nat.le_ceil _)) (U.fill_bound w (n+1) (Nat.le_ceil _))
    (Nat.lt_succ_self n) t
  dsimp only
  rw [←a]
  exact ⟨g.mem _ (fun _ v => U.restrict_output π w v),
    h.mem _ (fun _ v => U.restrict_output π w v)⟩

theorem invariant (s : Schedule ι H N) (π : Projection ι G) (S : Set (Space ι))
    {z : (formalResolution ι H N).index →₀ Normal G}
    (u : z ∈ (formalResolution ι H N).restricted π S n) :
    let U := formalResolution ι H N
    (U.actual π s.t).d z ∈ U.restricted π S (n-1) ∧
    (U.actualFill π s.t).value n z ∈ U.restricted π S (n+1) := by
  dsimp only
  constructor
  · exact Refinement.map_of_span (fun _ v => (invariant_item s π S v).1) u
  · exact Refinement.map_of_span (fun _ v => (invariant_item s π S v).2) u

theorem row_invariant (s : Schedule ι H N) (π : Projection ι G) (S : Set (Space ι))
    (i : (formalResolution ι H N).index)
    (u : Supports S ((formalResolution ι H N).assigned i)) :
    let U := formalResolution ι H N
    (U.actual π s.t).row i ∈ U.restricted π S (U.height i-1) := by
  let U := formalResolution ι H N
  have v : U.regularItem π S (U.height i) (Tensor.node G i) := by
    refine ⟨i,[1],u,rfl,?_,rfl⟩
    intro g h
    rw [List.mem_singleton.mp h]
    exact ⟨1,map_one _,by intro v _ x; rw [action_one];rfl⟩
  dsimp only
  rw [←Tensor.node_d]
  exact (invariant_item s π S v).1

end HaefligerThurston.Fourier.Center
