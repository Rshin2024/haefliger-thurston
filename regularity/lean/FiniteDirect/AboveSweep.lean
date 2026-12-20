import FiniteDirect.Order
import FiniteDirect.AboveMix
import FiniteDirect.ReadCutSlide

/-!
# The prism from short probes to the sphere atlas

On the first end the labels come from transport to each vertex.
On the second end the original finite chart weights have total mass one.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Above.Transport
open Hur SphereGlue Filter Strip AffinePlot
open scoped Topology unitInterval Classical
variable {n m k l : ℕ} {d : FramedCover n m (Edge k)} {h : Thick d} (p : Transport h)

/-- The two weighted lists, evaluated at a common parameter. -/
def sweep (F : C(S l,Edge k)) (x : S l × I) : Framed n :=
  mixPoint h.base (fun i => p.T (F x.1) (F (corner i)))
    (fun i => h.fn i (F x.1)) x.2 x.1 (d.w (F x.1))

def paths (F : C(S l,Edge k)) : C(S l,C(I,Framed n)) :=
  ContinuousMap.curry (package (basepoint n) (p.sweep F))

lemma paths_eq {F : C(S l,Edge k)} (hc : Continuous (p.sweep F)) (t : S l) (s : I) :
    p.paths F t s = p.sweep F (t,s) :=
  package_eq hc (t,s)

lemma sweep_cont {i : Fin (k+2)} {v : Probe l k} (hv : GoodProbe (p.side i) v) :
    Continuous (p.sweep ((facet i).comp (affineMap v))) := by
  let F := (facet i).comp (affineMap v)
  have hc (j : IX l) : Compatible (along p.T F) Set.univ
      (fun t => p.T (F t) (F (corner j))) := by
    have hj : F (corner j) = facet i (v j) := congrArg (facet i) (affine_corner v j)
    rw [hj]
    exact hv.compatible j
  have hd : Diagonal (along p.T F) :=
    (diagonal (p.valid i)).pull (affineMap v).continuous
  exact mix_cont (along p.T F) hd h.base
    (fun j t => p.T (F t) (F (corner j))) (fun j t => h.fn j (F t))
    (ContinuousMap.id _) (d.w.comp F) (fun j => F ⁻¹' d.U j)
    (fun j => (d.isOpen j).preimage F.continuous) hc
    (fun j => (p.compatible j).pull F.continuous) (d.pull F).support

lemma sweep_face (F : C(S (l+1),Edge k)) (j : Fin (l+2)) (t : S l) (s : I) :
    p.sweep F (insert j t,s) = p.sweep (face j F) (t,s) := by
  unfold sweep
  rw [mix_face]
  have he (a : V l) : face j F (corner a) = F (corner (j.succAbove a)) := by
    have e : insert j (corner a) = corner (j.succAbove a) :=
      (ContinuousMap.congr_fun (affine_face j) _).symm.trans (affine_corner _ a)
    exact congrArg F e
  simp only [he,Function.comp_def]
  rfl

lemma paths_face {F : C(S (l+1),Edge k)} (hc : Continuous (p.sweep F))
    (j : Fin (l+2)) : face j (p.paths F) = p.paths (face j F) := by
  have hc' : Continuous (p.sweep (face j F)) := by
    exact (hc.comp ((insert j).continuous.prodMap continuous_id)).congr
      (fun x => p.sweep_face F j x.1 x.2)
  apply ContinuousMap.ext
  intro t
  apply ContinuousMap.ext
  intro u
  exact (p.paths_eq hc _ _).trans ((p.sweep_face F j t u).trans (p.paths_eq hc' _ _).symm)

def pathReader : Reader (sing (Edge k)) (sing C(I,Framed n)) :=
  ⟨fun f v => p.paths (f.comp (affineMap v))⟩

lemma path_good {d : FramedCover n m (Edge (k+1))} {h : Thick d} (p : Transport h)
    (i : Fin (k+3)) : p.pathReader.Good (facet i) := by
  constructor
  · intro x
    filter_upwards [good_probes (T:=p.side i) (p.valid i) (k+1) x] with v hv
    intro j
    have e : face j ((facet i).comp (affineMap v)) =
        (facet i).comp (affineMap (v ∘ j.succAbove)) := by
      apply ContinuousMap.ext
      intro t
      exact congrArg (facet i) (ContinuousMap.congr_fun (affine_precomp v j.succAbove) t)
    exact (p.paths_face (p.sweep_cont hv) j).trans (congrArg p.paths e)
  intro j _
  filter_upwards with v
  apply congrArg p.paths
  apply ContinuousMap.ext
  intro t
  have e : bary (bary (facePoints j) ∘ v) t = insert j (bary v t) :=
    (bary_comp (facePoints j) v t).symm.trans
      (ContinuousMap.congr_fun (affine_face j) (bary v t))
  exact congrArg (facet i) e

end FiniteOrderTools.FiniteGerms.Above.Transport
