import TransportCore.WallPassage
import TransportCore.WallSection

/-! A span with two projections and arbitrary vertex graph sections.
The second resolution has exactly the same generator set and heights. -/
noncomputable section
namespace FiniteOrderTools.Wall.Tuples
open FiniteOrderTools.Refinement.Tuples
variable {F G I : Type} [Monoid F] [Monoid G] {h : I → ℕ}


def left (ω : F → G) : Split (push (MonoidHom.fst F G)) :=
  sectionData _ (fun x => (x,ω x)) (fun _ => rfl)

def right (σ : G → F) : Split (push (MonoidHom.snd F G)) :=
  sectionData _ (fun y => (σ y,y)) (fun _ => rfl)

variable (ω : F → G) (Y : Matrix (shape F) h)

def intermediate : Matrix (shape (F × G)) h := (left ω).lifted Y

theorem intermediate_port :
    (intermediate ω Y).Port Y (push (MonoidHom.fst F G)) :=
  (left ω).lifted_projects Y

def transfer : Matrix (shape G) h :=
  (intermediate ω Y).change (push (MonoidHom.snd F G))

def transfer_fill (σ : G → F) (u : Y.Filler) : (transfer ω Y).Filler :=
  (right σ).down ((intermediate ω Y).changed _) ((left ω).up (intermediate_port ω Y) u)

theorem transfer_iff (σ : G → F) :
    Nonempty (transfer ω Y).Filler ↔ Nonempty Y.Filler :=
  ((right σ).equivalent ((intermediate ω Y).changed _)).symm.trans
    ((left ω).equivalent (intermediate_port ω Y))

end FiniteOrderTools.Wall.Tuples
