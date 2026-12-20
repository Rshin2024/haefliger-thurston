import FourierGraphColorBase
/-!
# The actual forgetful maps, projections to a single color and their marked kernels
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

lemma retain (l : κ'→κ) (F : Palette ι κ (Fin (n+1))) :
    (Diagram.retainColors (act ι) l).pass (realize F) = realize (restrict F l) :=
  Diagram.Morph.pass_trace ..

lemma each (i : κ) (F : Palette ι κ (Fin (n+1))) :
    (Diagram.each (act ι) i).pass (realize F) =
      Diagram.trace ((inclusion (act ι)).send (get F i)) (simplex (Graph.whole n)) :=
  Diagram.Morph.pass_trace ..

lemma Single.retain (l : κ'→κ) (u : Single E d A n z) :
    Single E d A n ((Diagram.retainColors (act ι) l).pass z) := by
  obtain ⟨F,h,rfl⟩ := u
  exact ⟨_,h.restrict l,Color.retain ..⟩

lemma Marked.retain (l : κ'→κ) (u : Marked E V d A n z) :
    Marked E V d A n ((Diagram.retainColors (act ι) l).pass z) := by
  obtain ⟨F,H,h,rfl⟩ := u
  refine ⟨_,_,h.restrict l,?_⟩
  rw [difference_eq,map_sub,Color.retain,Color.retain,difference_eq]

lemma Marked.each (i : κ) (u : Marked E V d A n z) :
    Graph.Marked V d A n ((Diagram.each (act ι) i).pass z) := by
  obtain ⟨F,H,h,rfl⟩ := u
  refine ⟨get F i,get H i,⟨h.left.small i,h.right.small i,h.close i⟩,?_⟩
  rw [difference_eq,map_sub,Color.each,Color.each]
  rfl

lemma Good.compare (h : Good E d A F) (i j : κ) :
    Graph.Marked E d A n
      ((Diagram.each (act ι) i).pass (realize F)-(Diagram.each (act ι) j).pass (realize F)) := by
  refine ⟨get F i,get F j,⟨h.small i,h.small j,h.same i j⟩,?_⟩
  rw [each,each]
  rfl

lemma kill (l : κ'→κ) (e : restrict F l=restrict H l) :
    (Diagram.retainColors (act ι) l).pass (difference F H) = 0 := by
  rw [difference_eq,map_sub,retain,retain,e,sub_self]

lemma diagonal_action (l : κ'→κ) (a : Diagram.Chains (act ι)) (z : Cycle ι κ) :
    (Diagram.retainColors (act ι) l).pass ((Diagram.diagonal (act ι) κ).left.act a z) =
      (Diagram.diagonal (act ι) κ').left.act a ((Diagram.retainColors (act ι) l).pass z) :=
  Diagram.retain_act ..

lemma kernel_action (l : κ'→κ) (a : Diagram.Chains (act ι)) (z : Cycle ι κ)
    (e : (Diagram.retainColors (act ι) l).pass z=0) :
    (Diagram.retainColors (act ι) l).pass ((Diagram.diagonal (act ι) κ).left.act a z) = 0 := by
  rw [diagonal_action,e,map_zero]

lemma kernel_face (l : κ'→κ) (z : Cycle ι κ)
    (e : (Diagram.retainColors (act ι) l).pass z=0) :
    (Diagram.retainColors (act ι) l).pass (Diagram.face (base ι κ) z) = 0 := by
  rw [Diagram.Morph.pass_face,e,map_zero]

end Color

end HaefligerThurston.Fourier.Graph
