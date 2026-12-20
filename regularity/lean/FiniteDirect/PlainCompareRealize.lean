import FiniteDirect.PlainCompareNerves
import FiniteDirect.GermFiber

/-!
# The homeomorphisms on the fat realizations commute with the derivative
-/
noncomputable section
namespace PlainFiniteHaefliger
open FiniteOrderTools
open scoped Topology unitInterval

variable [FiniteDirect.Regularity]

namespace Realization
variable {N : ℕ → Type} {d : ∀ k, V (k+1) → N (k+1) → N k}
    {D : FiniteGerms.Diagram} [∀ k, TopologicalSpace (N k)]
    (e : ∀ k, N k ≃ₜ D.obj k)
    (h : ∀ k i p, e k (d k i p) = D.face k i (e (k+1) p))

def up (z : Pieces N) : D.Space := D.cell z.2.1 (e z.1 z.2.2)

def down (z : D.Pieces) : Quot (Face d) :=
  Quot.mk _ ⟨z.1,z.2.1,(e z.1).symm z.2.2⟩

omit [FiniteDirect.Regularity] in
include h in
lemma up_face (a b : Pieces N) (q : Face d a b) : up e a = up e b := by
  cases q with
  | glue i t p =>
    exact (D.cell_glue i t _).trans (congrArg (D.cell t) (h _ i p).symm)

omit [FiniteDirect.Regularity] in
include h in
lemma down_face (a b : D.Pieces) (q : D.Glue a b) :
    down (d:=d) e a = down (d:=d) e b := by
  cases q with
  | @face k i t p =>
    have he : d k i ((e (k+1)).symm p) = (e k).symm (D.face k i p) := by
      apply (e k).injective
      rw [h,Homeomorph.apply_symm_apply,Homeomorph.apply_symm_apply]
    exact (Quot.sound (.glue i t ((e (k+1)).symm p) : Face d _ _)).trans
      (congrArg (fun y => Quot.mk (Face d) ⟨k,t,y⟩) he)

def homeo : Quot (Face d) ≃ₜ D.Space where
  toFun := Quot.lift (up e) (up_face e h)
  invFun := Quot.lift (down e) (down_face e h)
  left_inv z := by
    induction z using Quot.ind with
    | mk a =>
      exact congrArg (fun y => Quot.mk (Face d) ⟨a.1,a.2.1,y⟩)
        ((e a.1).symm_apply_apply a.2.2)
  right_inv z := by
    induction z using Quot.ind with
    | mk a =>
      exact congrArg (D.cell a.2.1) ((e a.1).apply_symm_apply a.2.2)
  continuous_toFun := continuous_quot_lift (up_face e h) (by
    apply continuous_sigma_iff.mpr
    intro k
    exact (D.cell_continuous k).comp
      (continuous_fst.prodMk ((e k).continuous.comp continuous_snd)))
  continuous_invFun := continuous_quot_lift (down_face e h) (by
    apply continuous_sigma_iff.mpr
    intro k
    exact (continuous_quot_mk (r:=Face d)).comp
      ((continuous_sigmaMk («σ»:=fun j => Δ j × N j) (i:=k)).comp
        (continuous_fst.prodMk ((e k).symm.continuous.comp continuous_snd))))

end Realization

def germHomeo (n : ℕ) : BGamma n ≃ₜ FiniteGerms.BGamma n :=
  Realization.homeo (N:=GermNerve n) (d:=germFace n) (D:=FiniteGerms.gamma (E n))
    (germLevel n) (fun _ => germ_level_face)

def linearHomeo (n : ℕ) : BGL n ≃ₜ FiniteGerms.BGL n :=
  Realization.homeo (N:=LinearNerve n) (d:=linearFace n)
    (D:=FiniteGerms.bar (FiniteGerms.GL (E n)))
    (linearLevel n) (fun _ => linear_level_face)

lemma derivative_square (n : ℕ) (z : BGamma n) :
    linearHomeo n (normal n z) = FiniteGerms.normalBundle n (germHomeo n z) := by
  induction z using Quot.ind with
  | mk a =>
    exact congrArg ((FiniteGerms.bar (FiniteGerms.GL (E n))).cell a.2.1) (level_square a.2.2)

theorem normal_continuous (n : ℕ) : Continuous (normal n) :=
  (linearHomeo n).isEmbedding.continuous_iff.mpr
    (((FiniteGerms.normalBundle n).continuous.comp (germHomeo n).continuous).congr
      (fun z => (derivative_square n z).symm))

omit [FiniteDirect.Regularity] in
lemma linear_vertex (n : ℕ) : linearHomeo n (vertex n) = FiniteGerms.vertex n := rfl

def fiberHomeo (n : ℕ) : Framed n ≃ₜ FiniteGerms.Framed n := by
  refine ((germHomeo n).prodCongr
    ((Homeomorph.refl I).arrowCongr (linearHomeo n))).subtype ?_
  intro z
  change z.2 0 = normal n z.1 ∧ z.2 1 = vertex n ↔
    linearHomeo n (z.2 0) = FiniteGerms.normalBundle n (germHomeo n z.1) ∧
    linearHomeo n (z.2 1) = FiniteGerms.vertex n
  rw [← derivative_square,← linear_vertex,(linearHomeo n).injective.eq_iff,
    (linearHomeo n).injective.eq_iff]

/-- The first coordinate is the homeomorphism of germ realizations. -/
lemma fiber_projection (n : ℕ) (z : Framed n) :
    (fiberHomeo n z).val.1 = germHomeo n z.val.1 := rfl

/-- The entire path is transported by the linear homeomorphism, pointwise. -/
lemma fiber_path (n : ℕ) (z : Framed n) (t : I) :
    (fiberHomeo n z).val.2 t = linearHomeo n (z.val.2 t) := rfl

lemma fiber_basepoint (n : ℕ) :
    fiberHomeo n (basepoint n) = FiniteGerms.basepoint n := by
  apply Subtype.ext
  exact Prod.ext rfl (ContinuousMap.ext fun _ => linear_vertex n)

end PlainFiniteHaefliger
