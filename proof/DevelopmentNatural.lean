import DevelopmentAdmissible

/-! A common target chart respects the boundary and the signed
projection on all allowed inputs. -/
noncomputable section
namespace HaefligerThurston.Development.Finite
open Smooth Fourier Fourier.Vertical AffinePlot
open Refinement Refinement.Tuples
open scoped Classical Diagram
open Placement.Linear.Model
variable {ι I J : Type} [Fintype ι] {n m r : ℕ}
    {X Y : Stage ι I} {Z : Stage ι J}
    {a : ThinArray.Weight I} {x : FinPlot ι n}
    {α β : ι → ℝ} (L : Space ι ≃L[ℝ] Space ι)

open HaefligerThurston.Vertical
variable [Nonempty ι] (k : Next X Z)

include k
lemma record_pull (h : Fits X x) (v : Fin (m+1) → Fin (n+1)) :
    record L X.anchor Z.anchor (gen (M:=space ι) ((space ι).pull x v)) =
      encode (gen (M:=space ι) ((space ι).pull (label L X.anchor Z.anchor x) v)) := by
  rw [record_gen]
  change encode (gen (M:=space ι) (label L X.anchor Z.anchor (x.pull (corner ∘ v)))) = _
  rw [label,k.pull h,linear_pull]
  rfl

lemma simple (h : Fits X x) (w : Raw (Fin (n+1))) :
    record L X.anchor Z.anchor (Placement.Linear.Model.simplex (M:=space ι) x w) =
      encode (Placement.Linear.Model.simplex (M:=space ι) (label L X.anchor Z.anchor x) w) := by
  apply Placement.Linear.by_words
    (f:=(record L X.anchor Z.anchor).comp (Placement.Linear.Model.simplex (M:=space ι) x))
    (g:=encode.comp (Placement.Linear.Model.simplex (M:=space ι) (label L X.anchor Z.anchor x)))
  · simp only [AddMonoidHom.comp_apply,Placement.Linear.Model.simplex,
      Placement.Linear.draw_empty,map_zero]
  intro m v
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,simplex_vector,simplex_vector]
  exact record_pull L k h v

lemma forget {z : (space ι).A} (h : z ∈ admissible X) :
    record L X.anchor Z.anchor (project (space ι) z) = record L X.anchor Z.anchor z := by
  apply eq_of_span (f:=(record L X.anchor Z.anchor).comp (project (space ι))) _ h
  rintro _ ⟨n,x,hx,rfl⟩
  rw [AddMonoidHom.comp_apply,←simplex_id (M:=space ι) x,project_simplex,
    simple L k hx,simple L k hx,←project_simplex,normalized]

theorem commute {z : (space ι).A} (h : z ∈ admissible X) :
    record L X.anchor Z.anchor ((space ι).d z) =
      Diagram.face (principal ι) (record L X.anchor Z.anchor z) := by
  apply eq_of_span (f:=(record L X.anchor Z.anchor).comp (space ι).d)
    (g:=(Diagram.face _).comp (record L X.anchor Z.anchor)) _ h
  rintro _ ⟨n,x,hx,rfl⟩
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,←simplex_id (M:=space ι) x,
    simplex_d,simple L k hx,simple L k hx,←simplex_d,boundary]

end HaefligerThurston.Development.Finite
