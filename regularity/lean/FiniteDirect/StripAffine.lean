import FiniteDirect.StripBasic
import FiniteDirect.AffinePlotSimplex

/-! Additional affine pullbacks used to subdivide parameter simplices. -/
noncomputable section
namespace FiniteOrderTools.Strip
open AffinePlot

structure Affine (X : Obj) where
  read : ∀ {m n}, (V m → Point n) → X.simplex n → X.simplex m
  vertex : ∀ {m n} (u : V m → V n) (x : X.simplex n), read (corner ∘ u) x = X.pull u x
  comp : ∀ {k m n} (u : V m → Point n) (v : V k → Point m) (x : X.simplex n),
    read v (read u x) = read (fun i => bary u (v i)) x

namespace Affine
variable {X : Obj} (f : Affine X) {m n : ℕ}

lemma read_id (x : X.simplex n) : f.read corner x = x :=
  (f.vertex id x).trans (X.pull_id x)

lemma face_read (x : X.simplex n) (v : V (m+1) → Point n) (i : Fin (m+2)) :
    X.face i (f.read v x) = f.read (v ∘ i.succAbove) x := by
  rw [Obj.face,←f.vertex,f.comp]
  simp only [Function.comp_apply,bary_corner]
  rfl

end Affine
end FiniteOrderTools.Strip
