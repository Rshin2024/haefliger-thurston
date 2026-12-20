import PathsRouteBudget

/-! Retain the owner predicate through every directed operation. -/

noncomputable section
namespace HaefligerThurston.Paths
open Wall Refinement Refinement.Tuples
open scoped Classical Diagram

variable {I K A M : Type} [Ring A] [AddCommGroup M] {D : DGA A} {L : Shape D}
  {E : Alphabet L K} {W : Left L M} {N F : ℕ} {T : Motion E I N F}

def Guide.guard (G : Guide T W) (P : I → Prop)
    (h : ∀ i j k, T.edge i j k → P i → P j) : Guide T W where
  mark r i d z := P i ∧ G.mark r i d z
  face r i d z := P i ∧ G.face r i d z
  weaken a b e := ⟨e.1,G.weaken a b e.2⟩
  grade a b e := G.grade a b e.2
  idle a b e := ⟨e.1,G.idle a b e.2⟩
  down a b e := (G.down a b e.2).relax (fun _ t => ⟨e.1,t⟩)
  act a b l e := (G.act a b l e.2).relax (fun _ t => ⟨h _ _ _ l e.1,t⟩)
  split a b := (G.split a b).where_true _

namespace Manual
variable {ι X : Type} [Fintype ι] {p t : ℕ} {B : Manual ι I p} {δ : Localize.Gate ι p t}
  {i j : I} {F : Fourier.Graph.Model ι X}

def permit (B : Manual ι I p) (i : I) := B.active i ∨ B.height i=0

lemma Route.permit (e : B.Route δ i j F) (a : B.permit i) : B.permit j := by
  induction e with
  | unit => exact a
  | next x _ ih => exact ih (.inl x.target)

lemma edge_permit (B : Manual ι I p) (δ : Localize.Gate ι p t) (i j : I) (k : Symbol ι)
    (e : (B.motion δ).edge i j k) : B.permit i → B.permit j := by
  obtain ⟨_,x,_⟩ := e
  exact x.permit

end Manual
end HaefligerThurston.Paths
