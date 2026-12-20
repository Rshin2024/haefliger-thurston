import FiniteDirect.Order
import FiniteDirect.AboveSweep

/-!
# Exact matching after refinement for the comparison through degree n+1

The transport on a face and the independently chosen representative
of its class can differ away from the diagonal. At small enough probes
they give exactly the same first end of the comparison prism.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Above.Transport
open Hur SphereGlue Filter Strip AffinePlot
open FiniteTransport.Box (unitRegion obj rep_ofData)
open scoped Topology unitInterval
variable {n m k l : ℕ} {d : FramedCover n m (Edge k)} {h : Thick d} (p : Transport h)

lemma paths_zero {i : Fin (k+2)} {v : Probe l k} (hv : GoodProbe (p.side i) v) :
    endpoint false (p.paths ((facet i).comp (affineMap v))) = read h.base (p.side i) v := by
  let F := (facet i).comp (affineMap v)
  have e (j : IX l) : F (corner j) = facet i (v j) := congrArg (facet i) (affine_corner v j)
  apply ContinuousMap.ext
  intro t
  change p.paths F t 0 = _
  rw [p.paths_eq (p.sweep_cont hv),sweep,mix_zero,read_eq _ (p.valid i) hv]
  change (rooted _ (fun j => p.T (F t) (F (corner j)))).point t = _
  simp only [e]
  rfl

lemma paths_one {i : Fin (k+2)} {v : Probe l k} (hv : GoodProbe (p.side i) v) :
    endpoint true (p.paths ((facet i).comp (affineMap v))) =
      (d.realize.comp (facet i)).comp (affineMap v) := by
  apply ContinuousMap.ext
  intro t
  change p.paths _ t 1 = _
  rw [p.paths_eq (p.sweep_cont hv),sweep,mix_one]
  exact h.rooted_eq _

lemma first_match (i : Fin (k+2)) :
    Near (fun v : Probe k k =>
      endpoint false (p.pathReader.read (facet i) v) = (boxReader h.base).read (p.label i) v) := by
  intro x
  have e := rep_ofData (unitRegion n) (p.side i) (p.valid i)
  filter_upwards [good_probes (T:=p.side i) (p.valid i) k x,read_agree h.base e k x] with v hv he
  exact (p.paths_zero hv).trans he.symm

lemma last_match (i : Fin (k+2)) :
    Near (fun v : Probe k k =>
      endpoint true (p.pathReader.read (facet i) v) =
        (d.realize.comp (facet i)).comp (affineMap v)) := by
  intro x
  filter_upwards [good_probes (T:=p.side i) (p.valid i) k x] with v hv
  exact p.paths_one hv

theorem invisible {d : FramedCover n m (Edge (k+1))} {h : Thick d} (p : Transport h)
    (ex : Acyclic (obj (unitRegion n)) (n+1)) (hk : k+1 ≤ n+1) :
    Invisible d.realize :=
  invisible_transfer (X:=obj (unitRegion n)) (Y:=Framed n) (k:=k)
    p.label (ex k hk _ p.label_cycle) d.realize (boxReader h.base)
    (reader_good h.base) p.pathReader p.path_good p.first_match p.last_match

end FiniteOrderTools.FiniteGerms.Above.Transport
