import SheetRise

/-! Derivative and occurrence charges for the old differential at
fixed sheet length. -/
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

open Paths Wall Finsupp
variable {I : Type} {q : I → ℕ}
    {X₀ : Matrix (Diagram.shape (Graph.act ι)) q}
    {R : DiagramFilling (acting ι) p}

variable {C : Localize.Control D R} {v : Cut.Col ι R.Index (Bundle ι)}
    {s a b u w : ℕ}

variable {i : R.Index}

lemma seen_degree (u : Eligible D k j V n y) :
    y ∈ (W ι).grade n := by
  obtain ⟨F,_,rfl⟩ := u
  exact Diagram.Grid.trace_grade _ List.length_ofFn

lemma unit_term (e : Cut.degree R.h (l,i) + m = n) (w : (C.label i).active)
    (g : R.stage i≤a) (h : s≤l.length)
    (r : Terms (Eligible D k (R.stage i) (C.label i).walls m) b y) :
    Terms (term C s k a n) b (single (l,i) y) :=
  r.change (singleAddHom _) (fun x u => ⟨(l,i),m,x,e,⟨w,g,h,u⟩,rfl⟩)

lemma vertical_one (e : k<t) (q : n≤p+1) (w : Cut.degree R.h (l,i) + m=n)
    (u : allowed C s k a (l,i) m y) :
    Terms (term C s (k+1) (a+1) (n-1)) (p+2)
      (single (l,i) (sign _ (l.length+R.h i) ((W ι).d y))) := by
  obtain ⟨f,g,h,u⟩ := u
  cases m with
  | zero =>
    rw [(W ι).bottom (seen_degree u),map_zero,single_zero]
    exact Terms.empty
  | succ m =>
    have t := Saved.down u e (by omega)
    exact unit_term (show Cut.degree R.h (l,i) + m=n-1 by omega) f
      (g.trans (Nat.le_succ _)) h ((t.signed _).enlarge (by omega))

variable [DecidableEq ι]

lemma vertical_actor (e : k<t) (q : n≤p+1) (w : Cut.degree R.h (l,i) + m=n)
    (u : allowed C s k a (l,i) m y) :
    Terms (term C s (k+1) (a+1) (n-1)) (C.price a * 2^(p+2))
      (Cut.line l (sign _ l.length ((W ι).attach (R.X.row i) y))) := by
  obtain ⟨f,g,h,u⟩ := u
  dsimp only [Cut.degree] at w
  by_cases d : R.h i=0
  · rw [Left.row_zero R.X i d,map_zero,AddMonoidHom.zero_apply,map_zero,map_zero]
    exact Terms.empty
  rw [sign_natural]
  apply Terms.signed
  have y' := (C.row i f (by omega)).enlarge (C.mono g)
  apply y'.map ((Cut.line l).comp ((W ι).atCoeff y))
  rintro _ ⟨j,m',z,r,⟨v,c,b,t⟩,rfl⟩
  rw [AddMonoidHom.comp_apply,Left.atCoeff_single,Cut.line_one]
  exact unit_term (m:=m'+m) (by dsimp only [Cut.degree];omega) v
    (b.2.trans (Nat.add_le_add_right g _)) h (Saved.action u e t c.included b.2 (by omega))

end HaefligerThurston.Sheets
