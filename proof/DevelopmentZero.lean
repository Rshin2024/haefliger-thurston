import DevelopmentLayout
import TailPairs

/-! In actor degree zero, the unique shuffle agrees with the
geometric action on signed vertical chains. -/
noncomputable section
namespace HaefligerThurston.Development.Shift
open Smooth Fourier AffinePlot
open Refinement Refinement.Tuples
open Fourier.Vertical
open scoped Classical Diagram
open Placement.Linear.Model
open Development.Finite (space)
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {X Y : Stage ι I} {Z : Stage ι J} {n m r : ℕ}
    {a : ThinArray.Weight I} (u : Actor a X Y r)

open HaefligerThurston.Vertical
open Receipt.Edge (main applyAll execute_eval)
variable (g : Actor a X Y 0)

lemma point_shuffle (n : ℕ) :
    steps 0 n = word (List.ofFn (fun i : Fin (n+1) => ((0:Fin 1),i))) := by
  rw [steps,show Graph.whole 0 = [0] from rfl]
  have e : List.ofFn (fun i : Fin (n+1) => ((0:Fin 1),i)) =
      (Graph.whole n).map (fun i => ((0:Fin 1),i)) := by
    rw [Graph.whole,Diagram.whole,List.map_ofFn];rfl
  rw [e]
  cases k : Graph.whole n with
  | nil =>
    have h : (Graph.whole n).length=n+1 := List.length_ofFn
    rw [k,List.length_nil] at h;omega
  | cons => exact Tail.Bar.shuffle_left_point _ _ _

lemma combined_zero (z : X.chains a) :
    combined g z = project (Y.modelOf a) ((main g).linear z) := by
  apply on_gen (g:=(project (Y.modelOf a)).comp (main g).linear)
  intro n x
  rw [combined_gen,point_shuffle,input,Placement.Linear.draw_vector,
    AddMonoidHom.comp_apply,Map.linear_gen]
  rfl

lemma zero_action {z : I → (space ι).A} (h : z ∈ (X.signedSlots a).Q.chain n) :
    g.along z = applyAll g z := by
  obtain ⟨v,hv,rfl⟩ := h
  have e := (normalized_iff.mp (show v ∈ (Vertical.normalized (X.full a).tests).fit n from hv)).2
  change g.along ((X.full a).evaluate v) = applyAll g ((X.full a).evaluate v)
  rw [←arrays_eq_along,←simultaneous,combined_zero,execute_eval]
  exact congrArg (Y.full a).evaluate ((Vertical.norm.natural_map (main g) v).symm.trans
    (congrArg (main g).linear e))

end HaefligerThurston.Development.Shift
