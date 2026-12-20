import DiagramAffine
import DiagramRun

/-! Augmentation, degree-zero comparisons and the exact initial section. -/
noncomputable section
namespace HaefligerThurston.Diagram
open Wall Wall.Tuples.Tensor
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {G I J A : Type} [Group G] [Monoid A] {π : G →* A}
    {h : I → ℕ} {l : J → ℕ} {n : ℕ} {s : Style π}
    {U : Matrix (Wall.Tuples.shape G) h} {V : Matrix (Wall.Tuples.shape G) l}
    {x : Col I G} {y z : Col J G}

def liftMark (s : Style π) (a : Mark U) : Mark (liftModule s U) where
  at0 := a.at0
  unique := a.unique
  cycles i := by
    apply (Matrix.projected (forget π) _).mp
    rw [show (forget π).send ((liftModule s U).row i) = U.row i from
      s.split.lifted_projects U i]
    exact a.cycles i

lemma base_map (s : Style π) (F : Arrow U V) (a : Mark U) (b : Mark V)
    (e : F.row a.at0 = b.base) :
    (liftMap s F).row (liftMark s a).at0 = (liftMark s b).base := by
  change (liftMap s F).row a.at0 = _
  rw [arrow_zero s F a.low0,e,Mark.base,Split.sectionOp,diag_single]
  exact congrArg (Finsupp.single b.at0) (s.point_eq 1)

open Fourier.Tower.Seed

lemma start_cycle (s : Style π) (z : Col Unit G) (n : ℕ) :
    liftZ s (matrix G) n z = s.split.sectionOp z := by
  apply liftZ_exact
  have u : z = Finsupp.single () (z ()) := by
    apply Finsupp.ext
    intro i
    cases i;rw [Finsupp.single_eq_same]
  have e := (liftModule s (matrix G)).small ()
  have a : (liftModule s (matrix G)).row () = 0 := low_zero e
  obtain ⟨w,rfl⟩ : ∃ w, z = Finsupp.single () w := ⟨_,u⟩
  rw [Split.sectionOp,diag_single,Matrix.d,total_single,a,map_zero,add_zero,
    Matrix.d,total_single,show (matrix G).row () = 0 from rfl,map_zero,add_zero,
    diag_single]
  exact congrArg (Finsupp.single ()) (d_draw s.simplexFamily _)

lemma initial (s : Style π) (z : Normal G) (n : ℕ) :
    liftZ s (matrix G) n (attach G z) = Finsupp.single () (s.lift z) := by
  rw [start_cycle,show attach G z = Finsupp.single () z from rfl,Split.sectionOp,diag_single]
  rfl

end HaefligerThurston.Diagram
