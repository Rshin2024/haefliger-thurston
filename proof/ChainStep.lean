import ChainIncidence

/-! Transport of the metadata and row estimates through a whole
coordinate of the cut resolution. -/
noncomputable section
namespace HaefligerThurston.Localize
open Fourier Fourier.Graph Smooth Prefix.Phase Module
open Refinement Refinement.Tuples Wall Finsupp
open scoped Diagram Classical RealInnerProductSpace
variable {ι I J : Type} [Fintype ι] {n m k p t j a : ℕ}

variable {M : Type} [AddCommGroup M]
    {W : Paths.Left (Diagram.shape (Graph.act ι)) M}
    {R : DiagramFilling W p} {D : Gate ι p t}

variable [DecidableEq ι] [Nonempty ι]
namespace Control
variable (C : Control D R)

lemma adjusted (x : ι) (u : Cut.Index (Cuts p) R.Index)
    (a : (C.labelAt x u).active) (e : Cut.height R.h u ≤ p+2) :
    Terms (C.rowTest x u) (p+3+C.price (R.stage u.2)) ((Cut.resolved R.X (Cuts p)).row u) := by
  obtain ⟨⟨b,l⟩,i⟩ := u
  change (C.label i).active at a
  change Terms _ _ (-Cut.remove (Cut.cross (Refinement.Tuples.faces (b::l)) (single i 1) +
    Cut.line (b::l) (sign _ (b::l).length (R.X.row i))))
  rw [map_add]
  apply Terms.neg
  refine Terms.add ?_ (C.old x b l a e)
  change l.length + R.h i ≤ p+2 at e
  apply Terms.enlarge _ (by simp only [List.length_cons];omega : (b::l).length ≤ p+3)
  rw [←mul_one (b::l).length]
  have t := Diagram.Grid.faces_width (b::l)
  apply (Diagram.Grid.counted t (Cut.tensor (single i (1:Gauge.Tag ι))) (R:=fun v =>
    ∃ w, Face (b::l) w ∧ v=Cut.line w (single i 1))
      (fun w f => ⟨w,f,Cut.tensor_word ..⟩)).map
  rintro _ ⟨w,f,rfl⟩
  exact C.dropped x b l a f

def cut (x : ι) (P : Cut.Division W (Cuts p)) :
    Control D (R.cut P (primary p)) where
  label := C.labelAt x
  price n := p+3+C.price n
  mono _ _ a := Nat.add_le_add_left (C.mono a) _
  root := C.root
  start i := by
    change Function.update (C.label R.root).first x (primary p) i = primary p
    by_cases e : i=x
    · subst i; simp
    · rw [Function.update_of_ne e,C.start]
  budget i := Label.adjust_budget _ _ _ (C.budget i.2)
  row i a e := C.adjusted x i a e

lemma covers_cut (x : ι) (P : Cut.Division W (Cuts p)) {q : Set ι} (u : C.covers q) :
    (C.cut x P).covers (insert x q) :=
  fun i => Label.protect_update x _ _ (u i.2)

end Control
end HaefligerThurston.Localize
