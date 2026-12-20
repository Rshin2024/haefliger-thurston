import FiniteDirect.Order
import FiniteDirect.AboveShort
import FiniteDirect.AboveRealize

/-!
# Reading framed singular simplices from transverse germs

For each vertex of a small affine parameter probe, transport to that
vertex, read its endpoint and derivative at zero, and form ratios.
Arbitrary representatives are allowed. Their readings coincide on
all sufficiently small probes.
-/
noncomputable section
namespace FiniteOrderTools.FiniteGerms.Above
open Hur Strip AffinePlot Filter
open FiniteTransport (Data)
open FiniteTransport.Box (Valid unitRegion obj rep valid rep_pull restrictData)
open scoped Topology unitInterval Classical

variable {n k m : ℕ} {T U : Data n k} {v : Probe m k}

/-- Only small probes will be used. Values on other probes must still
belong to the singular object in order to define a linear operator. -/
def package {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y : Y) (f : X → Y) : C(X,Y) :=
  if h : Continuous f then ⟨f,h⟩ else ContinuousMap.const _ y

lemma package_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {y : Y} {f : X → Y} (h : Continuous f) (x : X) : package y f x = f x := by
  rw [package,dite_eq_left h]
  rfl

variable [FiniteDirect.Regularity]

def point (B : FrameGroup n) (T : Data n k) (v : Probe m k) (t : S m) : Framed n :=
  (rooted B (fun i => shortMap T v i t)).point t

def read (B : FrameGroup n) (T : Data n k) (v : Probe m k) : C(S m,Framed n) :=
  package (basepoint n) (point B T v)

lemma point_cont (B : FrameGroup n) (h : Valid (unitRegion n) T)
    (hv : GoodProbe T v) : Continuous (point B T v) :=
  continuous_rooted B (shortMap T v) (ContinuousMap.id _) (fun _ => Set.univ)
    (fun _ => isOpen_univ) _ ((diagonal h).pull (affineMap v).continuous)
    hv.compatible (fun _ => Set.subset_univ _)

lemma read_eq (B : FrameGroup n) (h : Valid (unitRegion n) T) (hv : GoodProbe T v)
    (t : S m) : read B T v t = point B T v t :=
  package_eq (point_cont B h hv) t

lemma point_face (B : FrameGroup n) (T : Data n k) (v : Probe (m+1) k)
    (i : Fin (m+2)) (t : S m) :
    point B T v (insert i t) = point B T (v ∘ i.succAbove) t := by
  have e : bary v (insert i t) = bary (v ∘ i.succAbove) t :=
    ContinuousMap.congr_fun (affine_precomp v i.succAbove) t
  unfold point
  rw [ReadCut.point_restrict (Fin.strictMono_succAbove i) (fun j => insert_other i t j)]
  unfold shortMap
  rw [e]
  rfl

lemma read_face (B : FrameGroup n) (h : Valid (unitRegion n) T)
    {v : Probe (m+1) k} (hv : GoodProbe T v) (i : Fin (m+2)) :
    face i (read B T v) = read B T (v ∘ i.succAbove) := by
  apply ContinuousMap.ext
  intro t
  exact (read_eq B h hv (insert i t)).trans ((point_face B T v i t).trans
    (read_eq B h (hv.restrict i.succAbove) t).symm)

lemma read_agree (B : FrameGroup n) (h : FiniteTransport.Box.EqOn (unitRegion n) T U)
    (m : ℕ) : Near (fun v : Probe m k => read B T v = read B U v) := by
  have e (x : S k) : ∀ᶠ p : S k × S k in 𝓝 (x,x), T p.1 p.2 =ᶠ[𝓝 0] U p.1 p.2 := by
    have c : Continuous (fun p : (S k × S k) × Model n => (p.1.1,p.1.2,p.2)) := by fun_prop
    have g := (c.tendsto ((x,x),0)).eventually (h x 0 (origin_in n))
    rw [nhds_prod_eq] at g
    exact g.curry
  intro x
  have ev := small_probes (fun a b => T a b =ᶠ[𝓝 0] U a b) e m x
  filter_upwards [ev] with v hv
  unfold read
  exact congrArg (package _) (funext fun t => rooted_congr B (hv t) t)

lemma read_side (B : FrameGroup n) (T : Data n (k+1)) (i : Fin (k+2))
    (v : Probe m k) :
    read B T (bary (facePoints i) ∘ v) = read B (restrictData i.succAbove T) v := by
  unfold read
  apply congrArg
  funext t
  apply rooted_congr
  intro j
  have e : bary (bary (facePoints i) ∘ v) t = insert i (bary v t) :=
    (bary_comp (facePoints i) v t).symm.trans
      (ContinuousMap.congr_fun (affine_face i) (bary v t))
  have g : bary (facePoints i) (v j) = insert i (v j) :=
    ContinuousMap.congr_fun (affine_face i) (v j)
  unfold shortMap
  rw [e,Function.comp_apply,g]
  exact EventuallyEq.rfl

def boxReader (B : FrameGroup n) : Reader (obj (unitRegion n)) (sing (Framed n)) :=
  ⟨fun x v => read B (rep x) v⟩

lemma reader_good (B : FrameGroup n)
    (x : (obj (unitRegion n)).simplex (k+1)) : (boxReader B).Good x := by
  constructor
  · intro a
    filter_upwards [good_probes (valid x) (k+1) a] with v hv
    exact fun i => read_face B (valid x) hv i
  intro i a
  filter_upwards [read_agree B (rep_pull i.succAbove x) k a] with v hv
  exact (read_side B (rep x) i v).trans hv.symm

end FiniteOrderTools.FiniteGerms.Above
