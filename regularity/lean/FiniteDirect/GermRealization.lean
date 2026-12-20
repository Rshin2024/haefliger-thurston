import FiniteDirect.Order
import FiniteDirect.GermNerve

/-!
The fat geometric realization of the nerve, with the quotient topology.
The disjoint union is indexed by simplex dimension, with the actual
topology of the string space at each level. Only faces are glued.
-/
noncomputable section
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

open Hur (S insert)

structure Diagram where
  obj : ℕ → Type
  [space : ∀ k, TopologicalSpace (obj k)]
  face : ∀ k, Fin (k+2) → C(obj (k+1),obj k)

attribute [instance] Diagram.space

namespace Diagram

abbrev Pieces (D : Diagram) := Σ k : ℕ, S k × D.obj k

inductive Glue (D : Diagram) : D.Pieces → D.Pieces → Prop where
  | face {k : ℕ} (i : Fin (k+2)) (t : S k) (a : D.obj (k+1)) :
      Glue D ⟨k+1,insert i t,a⟩ ⟨k,t,D.face k i a⟩

abbrev Space (D : Diagram) := Quot D.Glue

def cell (D : Diagram) (t : S k) (a : D.obj k) : D.Space :=
  Quot.mk _ ⟨k,t,a⟩

lemma cell_glue (D : Diagram) (i : Fin (k+2)) (t : S k) (a : D.obj (k+1)) :
    D.cell (insert i t) a = D.cell t (D.face k i a) :=
  Quot.sound (.face i t a)

def point (D : Diagram) (a : D.obj 0) : D.Space :=
  D.cell (stdSimplex.vertex 0) a

lemma cell_continuous (D : Diagram) (k : ℕ) :
    Continuous (fun p : S k × D.obj k => D.cell p.1 p.2) :=
  (continuous_quot_mk (r:=D.Glue)).comp
    (continuous_sigmaMk («σ»:=fun n : ℕ => S n × D.obj n) (i:=k))

variable {D D' : Diagram}

structure Transform (D D' : Diagram) where
  app : ∀ k, C(D.obj k,D'.obj k)
  respects : ∀ k i a, app k (D.face k i a) = D'.face k i (app (k+1) a)

def Transform.read (f : D.Transform D') (z : D.Pieces) : D'.Space :=
  D'.cell z.2.1 (f.app z.1 z.2.2)

lemma Transform.glued (f : D.Transform D') (a b : D.Pieces) (h : D.Glue a b) :
    f.read a = f.read b := by
  cases h with
  | face i t u =>
    change D'.cell (insert i t) (f.app _ u) =
      D'.cell t (f.app _ (D.face _ i u))
    rw [cell_glue,f.respects]

def Transform.realize (f : D.Transform D') : C(D.Space,D'.Space) :=
  ⟨Quot.lift f.read f.glued,continuous_quot_lift f.glued (by
    apply continuous_sigma_iff.mpr
    intro i
    exact (D'.cell_continuous i).comp
      (continuous_fst.prodMk ((f.app i).continuous.comp continuous_snd)))⟩

lemma Transform.realize_cell (f : D.Transform D') (t : S k) (a : D.obj k) :
    f.realize (D.cell t a) = D'.cell t (f.app k a) := rfl

lemma Transform.realize_point (f : D.Transform D') (a : D.obj 0) :
    f.realize (D.point a) = D'.point (f.app 0 a) := rfl

end Diagram

variable [FiniteDirect.Regularity]

def gamma (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Diagram where
  obj := Strings E
  face _ i := restrictΓ E i.succAbove

def bar (G : Type) [Group G] [TopologicalSpace G] : Diagram where
  obj := Lists G
  face _ i := restrictG G i.succAbove

def normal (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Diagram.Transform (gamma E) (bar (GL E)) where
  app := normalSimplex E
  respects _ i x := natural i.succAbove x

lemma gamma_faces (i : Fin (k+3)) (j : Fin (k+2)) (a : (gamma E).obj (k+2)) :
    (gamma E).face k (j.predAbove i) ((gamma E).face (k+1) (i.succAbove j) a) =
      (gamma E).face k j ((gamma E).face (k+1) i a) := by
  apply Subtype.ext
  exact Prod.ext (funext fun l => congrArg a.val.1
      (Fin.succAbove_succAbove_succAbove_predAbove i j l))
    (funext fun l => funext fun m => congrArg₂ a.val.2
      (Fin.succAbove_succAbove_succAbove_predAbove i j l)
      (Fin.succAbove_succAbove_succAbove_predAbove i j m))

omit [FiniteDirect.Regularity] in
lemma bar_faces {G : Type} [Group G] [TopologicalSpace G] (i : Fin (k+3))
    (j : Fin (k+2)) (a : (bar G).obj (k+2)) :
    (bar G).face k (j.predAbove i) ((bar G).face (k+1) (i.succAbove j) a) =
      (bar G).face k j ((bar G).face (k+1) i a) :=
  Subtype.ext (funext fun l => funext fun m => congrArg₂ a.val
    (Fin.succAbove_succAbove_succAbove_predAbove i j l)
    (Fin.succAbove_succAbove_succAbove_predAbove i j m))

end FiniteOrderTools.FiniteGerms
