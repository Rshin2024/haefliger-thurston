import DevelopmentLift

/-! The pointwise lift on normalized chains preserves the differential
and the grading. On the span of small arrows it preserves binary products. -/
noncomputable section
namespace HaefligerThurston.Development
open Smooth Fourier AffinePlot AffinePlot.Sheets
open Refinement Refinement.Tuples Diagram
open scoped Classical Diagram
variable {ι X Y I : Type} [Fintype ι] {n m r : ℕ}

abbrev Original (ι : Type) [Fintype ι] := Chains (Graph.act ι)
abbrev Raised (ι : Type) [Fintype ι] := Chains (principal ι)

def recipe (ι : Type) [Fintype ι] : Recipe (Graph.act ι) (Raised ι) where
  run F := Diagram.draw (raise F)
  nat F g z := draw_pull (raise F) g z

def lift (ι : Type) [Fintype ι] : Original ι →+ Raised ι := (recipe ι).map

lemma draw_eq (F : Family (Graph.act ι) X) (x : Normal X) :
    lift ι (Diagram.draw F x) = Diagram.draw (raise F) x := (recipe ι).on_draw F x

lemma grade {x : Original ι} (h : x ∈ Diagram.grade (Graph.act ι) n) :
    lift ι x ∈ Diagram.grade (principal ι) n := by
  apply map_of_span _ h
  rintro _ ⟨Z,F,v,k,rfl⟩
  rw [draw_eq]
  exact draw_grade _ (simplex_grade k)

lemma differential (x : Original ι) : lift ι (D _ x) = D _ (lift ι x) := by
  apply DFunLike.congr_fun (Diagram.ext (f:=(lift ι).comp (D _)) (g:=(D _).comp (lift ι)) _) x
  intro X F z
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,d_draw,draw_eq,draw_eq,d_draw]

def controlled (ι : Type) [Fintype ι] : AddSubgroup (Original ι) :=
  AddSubgroup.closure {x | ∃ (X : Type) (F : Family (Graph.act ι) X) (z : Normal X),
    small F ∧ x = Diagram.draw F z}

lemma multiply {x y : Original ι} (h : x ∈ controlled ι) (k : y ∈ controlled ι) :
    lift ι (x*y) = lift ι x * lift ι y := by
  apply eq_of_span (f:=(lift ι).comp (rightMul _ y))
    (g:=(rightMul _ (lift ι y)).comp (lift ι)) _ h
  rintro _ ⟨X,F,v,h,rfl⟩
  apply eq_of_span (f:=(lift ι).comp (shuffle _ (Diagram.draw F v)))
    (g:=(shuffle _ (lift ι (Diagram.draw F v))).comp (lift ι)) _ k
  rintro _ ⟨Y,G,w,t,rfl⟩
  change lift ι (Diagram.draw F v * Diagram.draw G w) =
    lift ι (Diagram.draw F v) * lift ι (Diagram.draw G w)
  rw [Diagram.times,draw_eq,draw_eq,draw_eq,Diagram.times,join h t]

end HaefligerThurston.Development
