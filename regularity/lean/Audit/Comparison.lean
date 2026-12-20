import Audit.StringsRealization
import Audit.LinearFace
import Audit.Matrix

/-! Compare both fat nerves and their path fibers to ordinary strings
of consecutive arrows, with the derivative on each arrow. -/

noncomputable section
namespace RegularityProfile.Audit
open scoped Topology unitInterval

abbrev BLinearString (n : ℕ) := Quot (Face (linearStringFace n))

def linearRealizationHomeo (n : ℕ) : BGL n ≃ₜ BLinearString n :=
  fatHomeo (linearFace n) (linearStringFace n) (linearHomeo n)
    (fun _ p x => linearHomeo_face x p)

theorem linearRealizationHomeo_cell (n k : ℕ) (t : Δ k) (x : LinearNerve n k) :
    linearRealizationHomeo n (fatCell (linearFace n) k (t,x)) =
      fatCell (linearStringFace n) k (t,linearHomeo n k x) := rfl

def stringVertex (n : ℕ) : BLinearString n :=
  fatCell (linearStringFace n) 0 (stdSimplex.vertex 0, 1)

theorem linearRealizationHomeo_vertex (n : ℕ) :
    linearRealizationHomeo n (vertex n) = stringVertex n :=
  congrArg (fun s : LinearString n 0 => fatCell (linearStringFace n) 0 (stdSimplex.vertex 0,s))
    (Subsingleton.elim _ _)

variable [Regularity]

def stringDerivative (n k : ℕ) : C(GermString n k,LinearString n k) where
  toFun g i := normalDerivativeGL (g.val.2 i)
  continuous_toFun := continuous_pi fun i =>
    (normalDerivativeGL_continuous n).comp ((continuous_apply i).comp continuous_subtype_val.snd)

theorem derivative_square (n k : ℕ) (x : GermNerve n k) :
    linearHomeo n k (differentiate x) = stringDerivative n k (germStringHomeo n k x) :=
  funext fun _ => Units.ext rfl

theorem stringDerivative_face (n k : ℕ) (p : V (k+1)) (s : GermString n (k+1)) :
    stringDerivative n k (stringFace n k p s) =
      linearStringFace n k p (stringDerivative n (k+1) s) := by
  obtain ⟨x, rfl⟩ := (germStringHomeo n (k+1)).surjective s
  rw [← germStringHomeo_face, ← derivative_square, ← derivative_square, differentiate_face,
    linearHomeo_face]

def stringNormal (n : ℕ) : C(BGermString n,BLinearString n) :=
  fatMap (stringFace n) (linearStringFace n) (stringDerivative n) (stringDerivative_face n)

theorem normal_square (n : ℕ) (z : BGamma n) :
    linearRealizationHomeo n (normal n z) = stringNormal n (germRealizationHomeo n z) := by
  induction z using Quot.ind with
  | mk z =>
    obtain ⟨k,t,x⟩ := z
    exact congrArg (fun s => fatCell (linearStringFace n) k (t,s)) (derivative_square n k x)

abbrev StringFiber (n : ℕ) :=
  {z : BGermString n × C(I,BLinearString n) //
    z.2 0 = stringNormal n z.1 ∧ z.2 1 = stringVertex n}

def stringFiberHomeo (n : ℕ) : Framed n ≃ₜ StringFiber n := by
  refine ((germRealizationHomeo n).prodCongr
    ((Homeomorph.refl I).arrowCongr (linearRealizationHomeo n))).subtype ?_
  intro z
  change z.2 0 = normal n z.1 ∧ z.2 1 = vertex n ↔
    linearRealizationHomeo n (z.2 0) = stringNormal n (germRealizationHomeo n z.1) ∧
    linearRealizationHomeo n (z.2 1) = stringVertex n
  rw [← normal_square, ← linearRealizationHomeo_vertex, (linearRealizationHomeo n).injective.eq_iff,
    (linearRealizationHomeo n).injective.eq_iff]

theorem stringFiberHomeo_path (n : ℕ) (z : Framed n) (t : I) :
    (stringFiberHomeo n z).val.2 t = linearRealizationHomeo n (z.val.2 t) := rfl

end RegularityProfile.Audit
