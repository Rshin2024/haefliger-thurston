import PlainCompare
import DirectAnswer

/-!
# Smooth Haefliger–Thurston, in the single-file formulation

PlainQuestion.lean states the problem using only mathlib. The proof
uses a pointed homeomorphism of path-space fibers obtained by reading
the matrices together with their reverse entries. No geometric theorem
is a premise.
-/
noncomputable section
namespace PlainHaefliger
open HaefligerThurston
open scoped Topology

/-- Smooth Haefliger–Thurston in every codimension. -/
theorem solution : Question := answer HaefligerThurston.smooth

/-- The same connectivity statement at any point. -/
theorem any_point (n : ℕ) (y : Framed n) (i : ℕ) (hi : i ≤ 2*n) :
    Subsingleton (HomotopyGroup.Pi i (Framed n) y) := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · have he : i = 0 := by omega
    subst i
    let _ : PathConnectedSpace (Framed 0) :=
      ⟨⟨basepoint 0⟩,fun a b => (Zero.path a).trans (Zero.path b).symm⟩
    exact HomotopyGroup.pi0EquivZerothHomotopy.injective.subsingleton
  have h := all_frames n hn (fiberHomeo n y) i hi
  exact (onHomotopy (fiberHomeo n) y i).injective.subsingleton

/-- A prescribed map from a round sphere extends with its exact values. -/
theorem round_extension (n : ℕ) (hn : 0 < n) (i : ℕ) (hi : i ≤ 2*n)
    (f : C(↥(Metric.sphere (0 : E (i+1)) 1),Framed n)) :
    ∃ g : C(↥(Metric.closedBall (0 : E (i+1)) 1),Framed n),
      ∀ z : ↥(Metric.sphere (0 : E (i+1)) 1),
        g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩ = f z := by
  let e := fiberHomeo n
  obtain ⟨F,hF⟩ := DirectQuestion.extend n hn i hi
    ((⟨e,e.continuous⟩ : C(Framed n,Geometric.Framed n)).comp f)
  refine ⟨(⟨e.symm,e.symm.continuous⟩ : C(Geometric.Framed n,Framed n)).comp F,fun z => ?_⟩
  exact (congrArg e.symm (hF z)).trans (e.symm_apply_apply _)

theorem sphere_four (f : C(↥(Metric.sphere (0 : E 5) 1),Framed 2)) :
    ∃ g : C(↥(Metric.closedBall (0 : E 5) 1),Framed 2),
      ∀ z : ↥(Metric.sphere (0 : E 5) 1),
        g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩ = f z :=
  round_extension 2 (by decide) 4 le_rfl f

#print Question
#check solution
#check any_point
#check round_extension
#check sphere_four
#print axioms normal_continuous
#print axioms fiber_basepoint
#print axioms question_iff
#print axioms solution
#print axioms any_point
#print axioms round_extension
#print axioms sphere_four
end PlainHaefliger
