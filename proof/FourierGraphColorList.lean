import FourierGraphColorPack
/-!
# One canonical set of simultaneous normalized representatives of controlled width
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open HaefligerThurston.Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open AffinePlot Rapid
variable {X Y : Type} {n m k j r : ℕ} {d c ε : ℝ} {A B C : ℕ→ℝ}
  {p : Point n→Actual ι} {g : Point n→Lifts ι}
  {γ : Point m→Ω ι→Point n}

namespace Color
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Diagram.Grid
open scoped Diagram Classical
variable {κ κ' : Type} {E V W : Set (Ω ι)}

variable {z : Cycle ι κ} {F H : Palette ι κ (Fin (n+1))}

namespace Source
variable {r : ℕ}


def member (E : Set (Ω ι)) (d : ℝ) (A : ℕ→ℝ) (n : ℕ)
    (x : FreeAbelianGroup (Source ι κ)) :=
  ∃ F : Palette ι κ (Fin (n+1)), Good E d A F ∧ F.vertex 0=1 ∧ x=.of ⟨n,F⟩

lemma center_zero (F : Palette ι κ (Fin (n+1))) : (center F).vertex 0=1 :=
  mul_inv_cancel _

lemma letter (h : Single E d A n z) (a : Enough d A) :
    Terms (member E d (faceCost A n) n) (2^n) (unpack ι κ z) := by
  obtain ⟨F,f,rfl⟩ := h
  rw [realize,unpack_trace]
  apply counted (raw_width (show (whole n).length=n+1 from List.length_ofFn)) (view F)
  intro l hl
  obtain ⟨v,rfl⟩ := Gauge.list_of_length (show l.length=n+1 from hl)
  rw [view_word,Diagram.vector,atom]
  exact ⟨_,good_move (f.pull a v) _,center_zero _,rfl⟩

theorem list (h : Terms (Single E d A n) r z) (a : Enough d A) :
    Terms (member E d (faceCost A n) n) (r*2^n) (unpack ι κ z) :=
  h.map _ (fun _ p => letter p a)

theorem projects (h : Terms (Single E d A n) r z) :
    pack ι κ (unpack ι κ z) = z :=
  restored (h.mem _ (fun _ p => p.genuine))

theorem retained (h : Terms (Single E d A n) r z) (l : κ'→κ) :
    FreeAbelianGroup.map (keep (ι:=ι) l) (unpack ι κ z) =
      unpack ι κ' ((Diagram.retainColors (act ι) l).pass z) :=
  natural (h.mem _ (fun _ p => p.genuine)) _

lemma keep_zero (h : z∈genuine (base ι κ)) (l : κ'→κ)
    (e : (Diagram.retainColors (act ι) l).pass z = 0) :
    FreeAbelianGroup.map (keep (ι:=ι) l) (unpack ι κ z) = 0 := by
  rw [natural h,e,map_zero]

lemma forget_zero {Y : Type} [AddCommGroup Y] (h : z∈genuine (base ι κ)) (l : κ'→κ)
    (e : (Diagram.retainColors (act ι) l).pass z = 0)
    (u : Source ι κ → Y) (u' : Source ι κ' → Y)
    (v : ∀ x, u x=u' (keep l x)) :
    FreeAbelianGroup.lift u (unpack ι κ z)=0 := by
  have f (x : FreeAbelianGroup (Source ι κ)) : FreeAbelianGroup.lift u x=
      FreeAbelianGroup.lift u' (FreeAbelianGroup.map (keep (ι:=ι) l) x) := by
    induction x using FreeAbelianGroup.induction_on with
    | zero => simp
    | neg _ ih => simp only [map_neg,ih]
    | add _ _ ih ik => simp only [map_add,ih,ik]
    | of x =>
      change FreeAbelianGroup.lift u _ = FreeAbelianGroup.lift u' (FreeAbelianGroup.of (keep l x))
      rw [FreeAbelianGroup.lift_apply_of,FreeAbelianGroup.lift_apply_of,v]
  rw [f,keep_zero h l e,map_zero]

end Source
end Color

end HaefligerThurston.Fourier.Graph
