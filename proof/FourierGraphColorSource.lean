import FourierGraphColorSupport
/-!
# A degreewise section on simultaneous normalized tuples, before imposing repeated vertices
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


abbrev Source (ι κ : Type) [Fintype ι] := Σ n : ℕ, Palette ι κ (Fin (n+1))

namespace Source

def center (F : Palette ι κ (Fin (n+1))) := F.move (F.vertex 0)⁻¹

lemma center_move (F : Palette ι κ (Fin (n+1))) (u : κ→Actual ι) :
    center (F.move u) = center F := by
  apply Diagram.Family.ext
  · funext t
    change F.vertex t * u * (F.vertex 0 * u)⁻¹ = _
    rw [mul_inv_rev,←mul_assoc,mul_inv_cancel_right];rfl
  · funext t
    change F.value t * u * (F.vertex 0 * u)⁻¹ = _
    rw [mul_inv_rev,←mul_assoc,mul_inv_cancel_right];rfl

lemma plot_move (F : Palette ι κ (Fin (n+1))) (u : κ→Actual ι) (i : κ) :
    plots (F.move u) i = fun t => plots F i t * u i := rfl

lemma good_move (v : Good E d A F) (u : κ→Actual ι) : Good E d A (F.move u) := by
  constructor
  · intro i
    have h : normalizeAt (plots (F.move u) i)=normalizeAt (plots F i) :=
      (equivalent_iff _ _).mpr ⟨_,congrFun (plot_move F u i)⟩
    rw [h]
    exact v.small i
  · intro i j
    exact (v.same i j).right _ _

def atom : Diagram.Cell (model (κ→Actual ι))→FreeAbelianGroup (Source ι κ)
  | ⟨0,_⟩ => 0
  | ⟨_+1,F⟩ => FreeAbelianGroup.of ⟨_,center F⟩

def view (F : Palette ι κ X) : Raw X →+ FreeAbelianGroup (Source ι κ) :=
  FreeAbelianGroup.lift (fun l => atom (Diagram.label F l))

lemma view_word (F : Palette ι κ X) (l : List X) :
    view F (word l) = atom (Diagram.label F l) := FreeAbelianGroup.lift_apply_of _ _

lemma view_map (F : Palette ι κ Y) (f : X→Y) (v : Raw X) :
    view (F.pull f) v = view F (reindex f v) := by
  induction v using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l =>
    change view _ (word l) = view _ (reindex _ (word l))
    rw [view_word,reindex_word,view_word,Diagram.label_map]

lemma atom_move (F : Palette ι κ (Fin r)) (u : κ→Actual ι) :
    atom ⟨r,F.move u⟩ = atom ⟨r,F⟩ := by
  cases r with
  | zero => rfl
  | succ => rw [atom,atom,center_move]

lemma view_move (F : Palette ι κ X) (u : κ→Actual ι) (v : Raw X) :
    view (F.move u) v = view F v := by
  induction v using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of l =>
    change view _ (word l) = view _ (word l)
    rw [view_word,view_word]
    exact atom_move (F.pull l.get) _

def read (ι κ : Type) [Fintype ι] :
    Diagram.Recipe (model (κ→Actual ι)) (FreeAbelianGroup (Source ι κ)) where
  run F := (view F).comp (raw _)
  nat F f z := by rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,view_map,raw_maps]

lemma read_draw (F : Palette ι κ X) (x : Normal X) :
    (read ι κ).map (Diagram.draw F x) = view F (raw X x) := (read ι κ).on_draw _ _

lemma read_move (g : κ→Actual ι) (x : Diagram.Chains (model (κ→Actual ι))) :
    (read ι κ).map (x * Diagram.vertex _ g) = (read ι κ).map x := by
  induction x using Diagram.induction with
  | zero => rw [zero_mul]
  | neg _ ih => simp only [neg_mul,map_neg,ih]
  | add _ _ ih ik => simp only [add_mul,map_add,ih,ik]
  | init n F => rw [Diagram.move_draw,read_draw,read_draw,view_move]

def unpack (ι κ : Type) [Fintype ι] : Cycle ι κ →+ FreeAbelianGroup (Source ι κ) :=
  (Diagram.descend (read ι κ).map read_move).comp (retrieve (injective ι κ))

lemma unpack_trace (F : Palette ι κ X) (v : Normal X) :
    unpack ι κ (Diagram.trace ((inclusion (base ι κ)).send F) v) =
      view F (raw X v) := by
  rw [unpack,AddMonoidHom.comp_apply,retrieve_trace]
  exact read_draw _ _

end Source
end Color

end HaefligerThurston.Fourier.Graph
