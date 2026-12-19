import FiniteSlotQuiet

/-!
# Affine spectators during one-slot fragmentation

A second simplicial factor samples the graph at a fixed spatial point.
This lets us work directly in diagonal chains and later apply
Eilenberg--Zilber only to terms with a gap.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open AffinePlot (Point bary corner bary_corner)
open Placement.Linear Placement.Linear.Model

structure Action (M : Model) where
  sample : ∀ {m n}, M.obj n → (Fin (m+1) → Point n) → M.obj m
  based : ∀ {m n} (v : Fin (m+1) → Point n), sample (M.base n) v = M.base m
  corner : ∀ {m n} (x : M.obj n) (f : Fin (m+1) → Fin (n+1)),
    sample x (AffinePlot.corner ∘ f) = M.pull x f
  compose : ∀ {m n k} (x : M.obj n) (v : Fin (m+1) → Point n) (u : Fin (k+1) → Point m),
    sample (sample x v) u = sample x (fun i => bary v (u i))

abbrev both (M N : Model) : Model where
  obj n := M.obj n × N.obj n
  base n := (M.base n,N.base n)
  vertex x := Prod.ext (M.vertex x.1) (N.vertex x.2)
  pull x f := (M.pull x.1 f,N.pull x.2 f)
  identity _ := Prod.ext (M.identity _) (N.identity _)
  base_pull f := Prod.ext (M.base_pull f) (N.base_pull f)
  comp _ f g := Prod.ext (M.comp _ f g) (N.comp _ f g)

variable {M N : Model} {m k n : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def slotAction (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Action (model E) where
  sample x v := x.pull v
  based v := Plot.pull_base v
  corner _ _ := rfl
  compose := Plot.pull_comp

namespace Action

def product (A : Action M) (B : Action N) : Action (both M N) where
  sample x v := (A.sample x.1 v,B.sample x.2 v)
  based v := Prod.ext (A.based v) (B.based v)
  corner x f := Prod.ext (A.corner x.1 f) (B.corner x.2 f)
  compose _ v u := Prod.ext (A.compose _ v u) (B.compose _ v u)

variable (A : Action M)

lemma identity (x : M.obj n) : A.sample x (AffinePlot.corner (n:=n)) = x :=
  (A.corner x id).trans (M.identity x)

lemma pull (x : M.obj n) (v : Fin (m+1) → Point n) (f : Fin (k+1) → Fin (m+1)) :
    M.pull (A.sample x v) f = A.sample x (v ∘ f) := by
  rw [← A.corner,A.compose]
  simp only [Function.comp_def,bary_corner]

lemma change (x : M.obj n) (f : Fin (m+1) → Fin (n+1)) (v : Fin (k+1) → Point m) :
    A.sample (M.pull x f) v = A.sample x (fun i => bary (AffinePlot.corner ∘ f) (v i)) := by
  rw [← A.corner,A.compose]

end Action

abbrev slots (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (M : Model) :=
  both (model E) M

namespace Trees

open Diagram Diagram.Grid

variable (A : Action M)

def graph (x : (slots E M).obj n) (v : Fin (m+1) → Position E n) : (slots E M).obj m :=
  (evaluate x.1 v,A.sample x.2 (fun i => simplex (v i 0)))

lemma graph_base (v : Fin (m+1) → Position E n) :
    graph A ((slots E M).base n) v = (slots E M).base m :=
  Prod.ext (eval_base _) (A.based _)

lemma graph_pull (x : (slots E M).obj n) {v : Fin (m+1) → Position E n} (h : Applied x.1 v)
    (f : Fin (k+1) → Fin (m+1)) :
    (slots E M).pull (graph A x v) f = graph A x (v ∘ f) :=
  Prod.ext (eval_pull h f) (A.pull x.2 _ f)

lemma graph_change (x : (slots E M).obj n) (f : Fin (m+1) → Fin (n+1))
    (v : Fin (k+1) → Position E m) :
    graph A ((slots E M).pull x f) v = graph A x (Diagram.Grid.change E f ∘ v) := by
  refine Prod.ext (eval_change x.1 f v) ?_
  change A.sample (M.pull x.2 f) (fun i => simplex (v i 0)) =
    A.sample x.2 (fun i => simplex ((v i 0).map f))
  rw [A.change]
  simp only [coordinate_map]

lemma graph_const (x : (slots E M).obj n) (f : Fin (m+1) → Fin (n+1)) :
    graph A x (constant E ∘ f) = (slots E M).pull x f := by
  refine Prod.ext (eval_const _ _) ?_
  change A.sample x.2 (fun i => simplex (Bary.atPoint (f i))) = M.pull x.2 f
  rw [← A.corner]
  simp only [corner_eq,Function.comp_def]

end Trees
end HaefligerThurston.FiniteSlot
