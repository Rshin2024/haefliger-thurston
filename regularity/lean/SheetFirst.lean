import SheetFocus

/-! Eligibility of the distinguished lift in every positive degree. -/
noncomputable section
namespace HaefligerThurston.Sheets
open Smooth Fourier Fourier.Graph Fourier.Graph.Color
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι κ Λ X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A : ℕ → ℝ} {d : ℝ} {E : Set (Graph.Ω ι)}
    {F H : Palette ι κ (Fin (n+1))}
    {z : Cycle ι κ}
open Color.Source
variable {y : Bundle ι} {f h : Paint ι n}

variable {D : Gate ι p t} {V : Markers ι p} {l : List ι}

open Tower.Light

lemma primary_good (f : Letter ι n) (a : fit d A f)
    (h : Same E (sample f id) (fun _ => 1)) (hd : 0≤d) (b : ∀ i,0≤A i) :
    Color.Good E d A (primaryPaint f) := by
  have u (s : Set ι) : Smooth d A (normalizeAt (plots (primaryPaint f) s)) ∧
      Same E (plots (primaryPaint f) s) (fun _ => 1) := by
    unfold plots primaryPaint
    rw [get_combine]
    split
    · exact ⟨a,h⟩
    · have e : normalizeAt (fun _ : AffinePlot.Point n => (1:Actual ι)) = fun _ => 1 := by
        funext;exact mul_inv_cancel _
      change Smooth d A (normalizeAt (fun _ : AffinePlot.Point n => (1:Actual ι))) ∧ _
      rw [e]
      exact ⟨unit_smooth hd b,Same.refl _ _⟩
  exact ⟨fun i => (u i).1,fun i j => (u i).2.trans (u j).2.symm⟩

lemma id_ext (f : Letter ι n) :
    Color.restrict (primaryPaint f) (outside ι) =
      Diagram.Family.point (Diagram.Grid.model (Other ι→Actual ι)) (Fin (n+1)) 1 := by
  apply ext
  intro s
  change get (primaryPaint f) s.val = _
  rw [primaryPaint,get_combine,ite_eq_right s.property];rfl

lemma focus_kills (f : Letter ι n) (a : 0<n) :
    forget ι (realize (primaryPaint f)) = 0 := by
  rw [forget,restrict_realize,id_ext]
  have e : (Diagram.Grid.inclusion (base ι (Other ι))).send
      (Diagram.Family.point _ (Fin (n+1)) 1) = Diagram.Family.point _ _ 1 := by
    apply Diagram.Family.ext <;> rfl
  rw [Color.realize,e]
  exact constant_term _ _ (by rw [Graph.whole,Diagram.whole,List.length_ofFn];omega)

theorem first_mark {u : Graph.Chains ι} (a : Terms (occupant D) r u) (h : 0<p) :
    Terms (Eligible D 0 0 (primaryWalls ι p) p) r (focus ι u) ∧ forget ι (focus ι u) = 0 := by
  constructor
  · apply a.change
    rintro _ ⟨F,b,e,rfl⟩
    exact ⟨_,primary_good _ b e (D.pos _) (positive ι D.rates p 0),focused F⟩
  · have g := a.change (focus ι) (Q:=fun x => forget ι x=0) (by
      rintro _ ⟨F,b,e,rfl⟩
      rw [focused,focus_kills _ h])
    exact AddMonoidHom.mem_ker.mp (g.mem _ (fun _ e => AddMonoidHom.mem_ker.mpr e))

end HaefligerThurston.Sheets
