import EvaluationConsistent
/-!
# Evaluating a standalone unary word on the actual composite
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Input.comp (g h : Input ι) : Input ι where
  perm := g.perm*h.perm
  forward := g.forward.comp h.forward
  backward := h.backward.comp g.backward
  inside x hx := by rw [Equiv.Perm.mul_apply,h.inside x hx,g.inside x hx]

namespace Slots
variable {s : ℝ} {N : ℕ}

def standalone (hs : s ≤ 1) (w : FreeGroup (Single ι s N))
    (g : Input ι) (u β : Width.Param) : Equiv.Perm (Space ι) :=
  (letter hs N (firstArg ι)).word (existence ι) w (sample (fun _ => g) u β)

theorem unary_input (hs : s ≤ 1) (w : FreeGroup (Single ι s N))
    (g : Bool → Input ι) (u β : Width.Param) (b : Bool) :
    (letter hs N (pairField ι b)).word (existence ι) w (sample g u β) =
      standalone hs w (g b) u β := by
  unfold standalone
  refine unary_det hs ?_ ?_ ?_ w
  · rfl
  · rfl
  funext x
  exact (sample_recovers g u β b x).trans (sample_recovers (fun _ => g b) u β false x).symm

theorem unary_product (hs : s ≤ 1) (w : FreeGroup (Single ι s N))
    (g : Bool → Input ι) (u β : Width.Param) :
    (letter hs N (productArg ι)).word (existence ι) w (sample g u β) =
      standalone hs w ((g false).comp (g true)) u β := by
  unfold standalone
  refine unary_det hs ?_ ?_ ?_ w
  · rfl
  · rfl
  funext x
  exact (sample_product g u β x).trans
    (sample_recovers (fun _ => (g false).comp (g true)) u β false x).symm

end Slots
end HaefligerThurston.Evaluation
