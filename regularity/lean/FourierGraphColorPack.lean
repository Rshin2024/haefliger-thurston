import FourierGraphColorSource
/-!
# Retraction onto genuine chains and exact compatibility with every color restriction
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


def pack (ι κ : Type) [Fintype ι] : FreeAbelianGroup (Source ι κ) →+ Cycle ι κ :=
  FreeAbelianGroup.lift (fun a => realize a.2)

lemma pack_of (a : Source ι κ) : pack ι κ (.of a) = realize a.2 :=
  FreeAbelianGroup.lift_apply_of _ _

lemma pack_atom (F : Palette ι κ (Fin r)) :
    pack ι κ (atom ⟨r,F⟩) =
      Diagram.trace ((inclusion (base ι κ)).send F) (simplex (Diagram.whole r)) := by
  cases r with
  | zero =>
    rw [atom,map_zero,Diagram.whole,List.ofFn_zero,simplex_nil,map_zero]
  | succ n =>
    rw [atom,pack_of]
    change realize (center F) = _
    rw [realize,center,move_send,Diagram.trace_move]

lemma pack_view (F : Palette ι κ X) (v : Raw X) :
    pack ι κ (view F v)=Diagram.trace ((inclusion (base ι κ)).send F) (q X v) := by
  induction v using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l =>
    change pack _ _ (view _ (word l)) = Diagram.trace _ (q X (word l))
    rw [view_word,Diagram.label,pack_atom]
    change Diagram.trace (((inclusion (base ι κ)).send F).pull l.get) _ = _
    rw [Diagram.trace_pull,induced_simplex,Diagram.label_whole];rfl

lemma genuine_induction {P : Cycle ι κ→Prop}
    (zero : P 0) (add : ∀ x y, P x→P y→P (x+y)) (neg : ∀ x, P x→P (-x))
    (initial : ∀ r (F : Palette ι κ (Fin r)),
      P (Diagram.trace ((inclusion (base ι κ)).send F) (simplex (Diagram.whole r))))
    (h : z∈genuine (base ι κ)) : P z := by
  obtain ⟨x,rfl⟩ := h
  obtain ⟨x,rfl⟩ := Diagram.onto _ x
  induction x using Diagram.induction with
  | zero => simpa only [map_zero] using zero
  | neg _ ih => simpa only [map_neg] using neg _ ih
  | add _ _ ih ik => simpa only [map_add] using add _ _ ih ik
  | init r F =>
    change P ((inclusion (base ι κ)).pass (Diagram.trace F _))
    rw [Diagram.Morph.pass_trace]
    exact initial _ _

theorem restored (h : z∈genuine (base ι κ)) : pack ι κ (unpack ι κ z) = z := by
  refine genuine_induction (P:=fun z => pack ι κ (unpack ι κ z) = z) ?_ ?_ ?_ ?_ h
  · simp
  · intro x y ih ik;simp only [map_add,ih,ik]
  · intro x ih;simp only [map_neg,ih]
  · intro r F; rw [unpack_trace,pack_view,Diagram.Grid.restored]

def keep (l : κ'→κ) (u : Source ι κ) : Source ι κ' := ⟨u.1,restrict u.2 l⟩

lemma keep_atom (l : κ'→κ) (F : Palette ι κ (Fin r)) :
    FreeAbelianGroup.map (keep (ι:=ι) l) (atom ⟨r,F⟩) = atom ⟨r,restrict F l⟩ := by
  cases r with
  | zero => rw [atom,atom,map_zero]
  | succ => rw [atom,atom];exact FreeAbelianGroup.lift_apply_of _ _

lemma keep_view (l : κ'→κ) (F : Palette ι κ X) (v : Raw X) :
    FreeAbelianGroup.map (keep (ι:=ι) l) (view F v) = view (restrict F l) v := by
  induction v using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l' =>
    change FreeAbelianGroup.map _ (view _ (word l')) = view _ (word l')
    rw [view_word,view_word]
    exact keep_atom l (F.pull l'.get)

theorem natural (h : z∈genuine (base ι κ)) (l : κ'→κ) :
    FreeAbelianGroup.map (keep (ι:=ι) l) (unpack ι κ z) =
      unpack ι κ' ((Diagram.retainColors (act ι) l).pass z) := by
  refine genuine_induction (P:=fun z => FreeAbelianGroup.map (keep (ι:=ι) l) (unpack ι κ z) = unpack ι κ' ((Diagram.retainColors (act ι) l).pass z)) ?_ ?_ ?_ ?_ h
  · simp
  · intro x y ih ik;simp only [map_add,ih,ik]
  · intro x ih;simp only [map_neg,ih]
  · intro r F;
    rw [Diagram.Morph.pass_trace,unpack_trace,keep_view]
    exact (unpack_trace (restrict F l) _).symm

end Source
end Color

end HaefligerThurston.Fourier.Graph
