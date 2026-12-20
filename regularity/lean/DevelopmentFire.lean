import DevelopmentSelected

/-! Pointwise realization of a shuffle. It is used only on slots
admitting an honest simultaneous representative. -/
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
variable (i : I) {x : FinPlot ι n}

def cell (h : Fits X x) (v : path r n m) : FinPlot ι m :=
  u.execute i h (corner ∘ (Prod.fst ∘ v)) (corner ∘ (Prod.snd ∘ v))

def terms (h : Fits X x) : Raw (Grid r n) →+ (space ι).A :=
  Placement.Linear.draw (fun _ v => project (space ι) (gen (M:=space ι) (cell u i h v)))

def fire : (space ι).A →+ (space ι).A :=
  extend (fun n x => if e : Fits X x then terms u i e (steps r n) else 0)

omit [DecidableEq ι] in
lemma fire_gen (h : Fits X x) :
    fire u i (gen (M:=space ι) x) = terms u i h (steps r n) := by
  rw [fire,extend_gen,dite_eq_left h]

def arrays : (I → (space ι).A) →+ (I → (space ι).A) :=
  AddMonoidHom.pi (fun i => (fire u i).comp (Pi.evalAddMonoidHom _ i))

lemma eval_term (x : X.Entry a n) (v : path r n m) :
    ((Y.full a).atSlot i).linear (signed u x v) =
      project (space ι) (gen (M:=space ι) (cell u i (x.allowed i) v)) := by
  unfold signed Vertical.project
  rw [Vertical.norm.natural_map,Map.linear_gen]
  rfl

lemma eval_input (x : X.Entry a n) (z : Raw (Grid r n)) :
    ((Y.full a).atSlot i).linear (input u x z) = terms u i (x.allowed i) z := by
  unfold input terms
  rw [Placement.Linear.draw_target]
  apply congrArg (fun g => Placement.Linear.draw g z)
  exact funext fun _ => funext fun v => eval_term u i x v

lemma simultaneous (z : X.chains a) :
    (Y.full a).evaluate (combined u z) = arrays u ((X.full a).evaluate z) := by
  apply on_gen (f:=(Y.full a).evaluate.comp (combined u))
    (g:=(arrays u).comp (X.full a).evaluate)
  intro n x
  funext i
  change ((Y.full a).atSlot i).linear (combined u (gen x)) =
    fire u i (((X.full a).atSlot i).linear (gen x))
  rw [combined_gen,eval_input,Map.linear_gen]
  exact (fire_gen u i (show Fits X (x.slot i) from x.allowed i)).symm

theorem grade {z : I → (space ι).A} (h : z ∈ (X.signedSlots a).Q.chain n) :
    arrays u z ∈ (Y.signedSlots a).Q.chain (r+n) := by
  obtain ⟨x,hx,rfl⟩ := h
  exact ⟨combined u x,maps u (n:=n) hx.1,simultaneous u x⟩

end HaefligerThurston.Development.Shift
