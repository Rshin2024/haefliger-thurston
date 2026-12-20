import CutFilling
import TelescopeActual

/-! Actual torus cycles with finite stabilized truncations as input
for repeated spatial localization. -/
noncomputable section
namespace HaefligerThurston.Diagram
open Fourier Fourier.Tower Fourier.Tower.Round
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall Wall.Tuples.Bridge Wall.Tuples.Tensor Wall.Tuples.Paired
open HaefligerThurston.Telescope
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n m : ℕ}
    {t : Bootstrap.Parameters} {Q : Plan ι t} {seed : Bootstrap.Seed t (Frame ι)}
variable {x : Normal (Actual ι)} {R : Q.Run seed}

def pointed (R : Q.Run seed) : (ladder R).Based where
  mark n := root (result R n)
  arrow n := base_map _ _ _ _ (step R n).zero_basis

def beginAt (e : BoundsInLimit R x) :
    DiagramFilling (vertical (Torus.actionOf ι)) Q.d where
  Index := (ladder R).Index
  h := (ladder R).degree
  X := (ladder R).totalMatrix
  stage := (ladder R).time
  np := (ladder R).nearby
  keep _ := True
  vis := Ladder.visible (pointed R)
  root := .level 0 (result R 0).mark.at0
  bottom := (result R 0).mark.low0
  first := rfl
  value := orbit _ ((Torus.style ι).lift x)
  pieces := (records R).verticalSum
  fill := ⟨e.1,fun n m h i u => (e.2 n m h i u).1,
    fun n i u => (e.2 n n le_rfl i u).2⟩

variable {b : Prefix.Phase.Frame ι} {v : Pass.Solution b} {T : ℝ} {cap : ℕ}

def diagram (a : Seed.Launch v T cap m x) := beginAt (telescope a)

lemma diagram_source (a : Seed.Launch v T cap m x) :
    (diagram a).value = orbit _ ((Torus.style ι).lift x) := rfl

end HaefligerThurston.Diagram
