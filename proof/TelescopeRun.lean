import TelescopeLimit
import DiagramMarked

/-! The concrete shifted diagram indexed by the actual tower stages. -/
noncomputable section
namespace HaefligerThurston.Diagram
open Fourier Fourier.Tower Fourier.Tower.Round
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall Wall.Tuples.Bridge Wall.Tuples.Tensor Wall.Tuples.Paired
open HaefligerThurston.Telescope
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n m : ℕ}
    {t : Bootstrap.Parameters} {Q : Plan ι t} {seed : Bootstrap.Seed t (Frame ι)}

variable (R : Q.Run seed)

def ladder : Ladder (shape (Torus.actionOf ι)) where
  basis n := (result R n).index
  height n := (result R n).h
  matrix n := liftModule (Torus.style ι) (result R n).X
  arrow n := liftMap (Torus.style ι) (next R n).F

def records : Relations (ladder R) Q.d where
  cycle n := liftZ (Torus.style ι) (result R n).X Q.d (result R n).chain
  link n := liftB (Torus.style ι) (next R n).F Q.d (result R (n+1)).chain
    (result R n).chain (next R n).b
  cycle_degree n := (lifted_run R n).degree
  link_degree n := (lifted_successor R n).degree
  cycle_low n := (lifted_run R n).positive
  link_low n := (lifted_successor R n).positive
  closed n := (lifted_run R n).closed
  joined n := (lifted_successor R n).relation

omit [DecidableEq ι] [Nonempty ι] in
lemma start_binds {x : Normal (Actual ι)} {y : Col Unit (Actual ι)}
    (e : classes (Seed.attach _ x) = classes y) (n : ℕ) :
    project _ Unit (liftZ (Torus.style ι) (Seed.matrix _) n y) =
      Finsupp.single () (orbit _ ((Torus.style ι).lift x)) := by
  have w := class_zero.mp (show classes (y - Seed.attach _ x) = 0 by rw [map_sub,e,sub_self])
  have c := project_zero ((Style.Right.balanced (s:=Torus.style ι) Torus.right).sectionOp.relates w)
  rw [map_sub,map_sub,sub_eq_zero] at c
  rw [start_cycle,c,←start_cycle _ (Seed.attach _ x) n,initial,project_single]

omit [DecidableEq ι] [Nonempty ι] in
lemma start_frame {x : Normal (Actual ι)} {y : Col Unit (Actual ι)}
    (e : classes (Seed.attach _ x) = classes y) (n : ℕ)
    {f : Frame ι} (u : f = Seed.frame y m) :
    project _ f.index (liftZ (Torus.style ι) f.X n f.chain) =
      Finsupp.single f.mark.at0 (orbit _ ((Torus.style ι).lift x)) := by
  subst f
  exact start_binds e n

lemma start_value {x : Normal (Actual ι)} {y : Col Unit (Actual ι)}
    (e : classes (Seed.attach _ x) = classes y) (u : seed.start.payload = Seed.frame y m) :
    (records R).target 0 = Finsupp.single (.level 0 (result R 0).mark.at0)
      (orbit _ ((Torus.style ι).lift x)) := by
  have f : result R 0 = Seed.frame y m := by rw [result,R.start,u]
  rw [Relations.target,Relations.source,Ladder.includeAt,place_project]
  have a : project _ ((ladder R).basis 0) ((records R).cycle 0) =
      Finsupp.single (result R 0).mark.at0 (orbit _ ((Torus.style ι).lift x)) := start_frame e _ f
  rw [a]
  exact place_one _ _ _

end HaefligerThurston.Diagram
