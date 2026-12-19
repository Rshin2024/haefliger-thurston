import SheetOrdinary
import FourierEdgeSigned

/-! The elementary triangle identity on a whole tuple of genuine
parameterized maps, modulo independent constant right factors. -/
noncomputable section
namespace HaefligerThurston.Sheets.Triangle
open Smooth Fourier Fourier.Graph Fourier.Graph.Color AffinePlot
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι κ Λ X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A B : ℕ → ℝ} {d ε : ℝ} {E U V : Set (Graph.Ω ι)}
    {F H : Palette ι κ (Fin (n+1))} {f g : Paint ι 1}
    {z : Cycle ι κ} {y : Bundle ι}

def palette (u : κ → Point n → Actual ι) :=
  combine (fun i => Edge.model (u i))

def item (u : κ → Point n → Actual ι) := realize (palette u)

lemma actual (u : κ → Point n → Actual ι) (i : κ) :
    plots (palette u) i = u i := Edge.sample _

lemma same {F H : Palette ι κ (Fin (n+1))} (e : ∀ i, plots F i = plots H i) :
    F=H := by
  apply Sheets.ext
  intro i
  rw [←Edge.recover (get F i),←Edge.recover (get H i)]
  exact congrArg Edge.model (e i)

lemma recover (F : Palette ι κ (Fin (n+1))) : item (plots F) = realize F :=
  congrArg realize (same (actual _))

lemma move (u : κ → Point n → Actual ι) (b : κ→Actual ι) :
    item (fun i t => u i t * b i) = item u := by
  have e : palette (fun i t => u i t * b i) = (palette u).move b := rfl
  rw [item,e,realize,Diagram.Grid.move_send,Diagram.trace_move]
  rfl

lemma normalize (u : κ → Point n → Actual ι) :
    item (fun i => normalizeAt (u i)) = item u := move u (fun i => (u i (corner 0))⁻¹)

lemma side (u : κ → Point 2 → Actual ι) (i j : Fin 3) :
    item (fun a => u a ∘ Edge.side i j) =
    Diagram.trace ((Diagram.Grid.inclusion (base ι κ)).send (palette u)) (simplex [i,j]) := by
  let v : Fin 2 → Fin 3 := ![i,j]
  have e : Edge.side i j = bary (corner ∘ v) := by
    have a : (![corner i,corner j] : Fin 2→Point 2) = corner ∘ v := by
      funext b;fin_cases b <;> rfl
    rw [Edge.side,a]
  have h : palette (fun a => u a ∘ Edge.side i j) = (palette u).pull v := by
    apply same
    intro a
    rw [actual,plots_pull,actual,e]
  rw [item,h,realize_pull]
  rfl

lemma faces (u : κ → Point 2 → Actual ι) :
    Diagram.face _ (item u) =
      item (fun i => u i ∘ Edge.side 1 2) - item (fun i => u i ∘ Edge.side 0 2) +
      item (fun i => u i ∘ Edge.side 0 1) := by
  rw [side,side,side,item,realize,Diagram.face_trace]
  change Diagram.trace _ (Tuples.d _ (simplex [(0:Fin 3),1,2]))=_
  rw [simplex,d_q,boundary_word]
  simp only [faces_cons,faces_nil,map_zero,sub_zero,map_sub,prepend_word,simplex]
  abel

def line (u : Point n → Actual ι) (s : Set ι) (t : Point n) :=
  if s=∅ then u t else 1

lemma line_focus (u : Point n → Actual ι) : item (line u) = focus ι (Edge.item u) := by
  rw [Edge.item,focused,item]
  apply congrArg realize
  apply Sheets.ext
  intro s
  rw [primaryPaint,get_combine,palette,get_combine]
  by_cases e : s=∅
  · rw [ite_eq_left e,show line u s = u from funext fun _ => ite_eq_left e]
  · rw [ite_eq_right e,show line u s = (fun _ => 1) from funext fun _ => ite_eq_right e]
    rfl

end HaefligerThurston.Sheets.Triangle
