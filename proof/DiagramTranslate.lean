import DiagramSplit

/-! Compatibility with the right action of constant vertices. -/
noncomputable section
namespace HaefligerThurston.Diagram
variable {X Y Z V : Type} {n m k : ℕ}

variable {G A : Type} [Monoid G] [Monoid A] {π : G →* A}

open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples


def Family.move (F : Family π X) (g : G) : Family π X where
  vertex x := F.vertex x * g
  value p := F.value p * π g
  valid x := by rw [F.valid,map_mul]

lemma move_draw (F : Family π X) (x : Normal X) (g : G) :
    draw F x * vertex π g = draw (F.move g) x := by
  rw [vertex,times,pair_point,←draw_pull]
  have h : (F.join (Family.point π Unit g)).pull (fun t => (t,())) = F.move g := rfl
  rw [h]

lemma point_times (a b : G) : vertex π a * vertex π b = vertex π (a*b) := by
  rw [show vertex π a = draw (Family.point π Unit a) (simplex [()]) from rfl,move_draw]
  have h : (Family.point π Unit a).move b = Family.point π Unit (a*b) := by
    apply Family.ext
    · rfl
    · funext;exact (map_mul π a b).symm
  rw [h];rfl

namespace Style
structure Right (s : Style π) : Prop where
  section_right : ∀ g t, s.sectionAt (t.map (fun a => a*g)) = s.sectionAt t * π g
  blend_right : ∀ g b a c, s.blend b (a*π g) (c*π g) = s.blend b a c * π g

variable {s : Style π} (e : s.Right)
include e

theorem Right.lift (g : G) (x : Normal G) :
    s.lift (x*simplex [g]) = s.lift x * vertex π g := by
  rw [Style.lift,show x*simplex [g]=induced (fun t => t*g) x from product_right x g,move_draw,←draw_pull]
  have h : s.simplexFamily.pull (fun a => a*g) = s.simplexFamily.move g := by
    apply Family.ext
    · rfl
    · funext t;exact e.section_right _ _
  rw [h]

theorem Right.path (F : Family π X) (g : G) :
    s.path (F.move g) = (s.path F).move g := by
  apply Family.ext
  · rfl
  · funext t
    have r := e.section_right g (t.map (F.vertex ∘ Prod.snd))
    unfold Style.path Family.move
    dsimp only
    rw [←e.blend_right]
    exact congrArg (fun a => s.blend _ a _) r

theorem Right.H (g : G) (x : Chains π) : s.H (x * vertex π g) = s.H x * vertex π g := by
  induction x using Diagram.induction with
  | zero => simp
  | add _ _ ih ik => simp only [add_mul,map_add,ih,ik]
  | neg _ ih => simp only [neg_mul,map_neg,ih]
  | init n F => rw [move_draw,H_draw,H_draw,move_draw,e.path]

end Style
end HaefligerThurston.Diagram
