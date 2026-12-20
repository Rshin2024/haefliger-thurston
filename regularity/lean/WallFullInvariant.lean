import WallFullContraction
import WallInvariant

/-! Restriction to any common translation symmetry is preserved
by the augmented contraction as well as the differential. -/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall Wall.Tuples
open HaefligerThurston.Refinement.Tuples
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n m N p r k M : ℕ}

open AffinePlot.Sheets
variable {G : Type} [Monoid G] {l q : ℕ}

namespace StageData
variable (U : StageData ι H N) (π : Projection ι G) (S : Set (Space ι))

def actualCon (t : ℝ) := (U.actualMark π t).contract (U.actualFill π t)

lemma restricted_grade {x : U.index →₀ Normal G} (v : x ∈ U.restricted π S n) :
    x ∈ graded (shape G) U.height n := by
  suffices e : U.restricted π S n ≤ graded (shape G) U.height n from e v
  apply (AddSubgroup.closure_le _).mpr
  rintro z ⟨i,l,_,f,_,rfl⟩
  cases l with
  | nil => rw [simplex_nil,Finsupp.single_zero];exact AddSubgroup.zero_mem _
  | cons b bs =>
    rw [List.length_cons] at f
    exact single_degree _ _ (by omega) (gen_degree b bs)

lemma base_inside (t : ℝ) : (U.actualMark π t).base ∈ U.restricted π S 0 := by
  let a := U.actualMark π t
  have e : U.assigned a.at0 = ∅ := Finset.card_eq_zero.mp
    (Nat.eq_zero_of_le_zero ((U.rank a.at0).trans a.low0.le))
  apply AddSubgroup.subset_closure
  refine ⟨a.at0,[1],?_,by rw [a.low0];rfl,?_,rfl⟩
  · rw [e]
    exact fun _ h => False.elim (Finset.notMem_empty _ h)
  · intro g h
    rw [List.mem_singleton.mp h]
    exact ⟨1,map_one _,by intro v _ x;rw [action_one];rfl⟩

end StageData

theorem contraction_invariant (s : Schedule ι H N) (π : Projection ι G) (S : Set (Space ι))
    {z : (formalResolution ι H N).index →₀ Normal G}
    (v : z ∈ (formalResolution ι H N).restricted π S n) :
    ((formalResolution ι H N).actualCon π s.t).H z ∈
      (formalResolution ι H N).restricted π S (n+1) := by
  let U := formalResolution ι H N
  let a := U.actualMark π s.t
  let u := U.actualFill π s.t
  change a.assemble u z ∈ U.restricted π S (n+1)
  induction n generalizing z with
  | zero =>
    rw [a.assemble_val u (U.restricted_grade π S v),Mark.low_val]
    have t : a.reduce z ∈ U.restricted π S 0 := by
      rw [Mark.reduce_val]
      exact AddSubgroup.sub_mem _ v (AddSubgroup.zsmul_mem _ (U.base_inside π S s.t) _)
    exact (invariant s π S t).2
  | succ n ih =>
    rw [a.assemble_val u (U.restricted_grade π S v),Mark.higher_val]
    have g : (U.actual π s.t).d z ∈ U.restricted π S n := (invariant s π S v).1
    have t := ih g
    rw [a.assemble_val u (U.restricted_grade π S g)] at t
    exact (invariant s π S ((U.restricted π S (n+1)).sub_mem v t)).2

end HaefligerThurston.Fourier.Center
