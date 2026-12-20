import FiniteDirect.AboveMesh
import FiniteDirect.StripPairing

/-!
# Reading simplices only after sufficiently fine subdivision

The operator need agree with faces only near constant probes. This lets
the representatives of different transverse germs be chosen independently.
-/
noncomputable section
namespace FiniteOrderTools.FiniteGerms.Above
open Strip AffinePlot Filter Finsupp
open scoped Topology

variable {k m : ℕ} {X Y Z : Obj}

structure Reader (X Y : Obj) where
  read : ∀ {k m}, X.simplex k → Probe m k → Y.simplex m

namespace Reader

variable (R : Reader X Y)

def Good (x : X.simplex (k+1)) : Prop :=
  Near (fun v : Probe (k+1) (k+1) => ∀ i : Fin (k+2),
    Y.face i (R.read x v) = R.read x (v ∘ i.succAbove)) ∧
  ∀ i : Fin (k+2), Near (fun v : Probe k k =>
    R.read x (bary (facePoints i) ∘ v) = R.read (X.face i x) v)

def run (k q : ℕ) : X.Ch k →ₗ[ℤ] Y.Ch k :=
  linearCombination ℤ fun x => sumAt (fun v => Y.gen (R.read x v)) q

lemma run_gen (x : X.simplex k) (q : ℕ) :
    R.run k q (X.gen x) = sumAt (fun v => Y.gen (R.read x v)) q := by
  rw [run,Obj.gen,linearCombination_single,one_smul]

lemma commutes_gen (x : X.simplex (k+1)) (h : R.Good x) :
    ∀ᶠ q in atTop, Y.d k (R.run (k+1) q (X.gen x)) = R.run k q (X.d k (X.gen x)) := by
  let F : Probe (k+1) (k+1) → Y.Ch (k+1) := fun v => Y.gen (R.read x v)
  let G : Probe k (k+1) → Y.Ch k := fun v => Y.gen (R.read x v)
  have a : Near (fun v => (Y.d k).toAddMonoidHom (F v) =
      ∑ i : Fin (k+2), (-1:ℤ)^i.val • G (v ∘ i.succAbove)) := by
    intro t
    filter_upwards [h.1 t] with v hv
    simp only [F,G,LinearMap.toAddMonoidHom_coe,Obj.d_gen,hv]
  have b (i : Fin (k+2)) : ∀ᶠ q in atTop,
      sumAt (fun v => G (bary (facePoints i) ∘ v)) q =
        sumAt (fun v => Y.gen (R.read (X.face i x) v)) q := by
    apply sumAt_eq
    intro t
    filter_upwards [h.2 i t] with v hv
    exact congrArg Y.gen hv
  filter_upwards [sumAt_boundary F G _ a,eventually_all.mpr b] with q hq eq
  rw [run_gen,Obj.d_gen X,map_sum]
  simp only [map_zsmul,run_gen]
  simpa only [eq,F,LinearMap.toAddMonoidHom_coe] using hq

lemma commutes (z : X.Ch (k+1)) (h : ∀ x ∈ z.support, R.Good x) :
    ∀ᶠ q in atTop, Y.d k (R.run (k+1) q z) = R.run k q (X.d k z) := by
  filter_upwards [(eventually_all_finset z.support).mpr
    (fun x hx => R.commutes_gen x (h x hx))] with q hq
  exact Obj.on_support ((Y.d k).comp (R.run (k+1) q)) ((R.run k q).comp (X.d k)) z hq

lemma cycle (z : X.Ch (k+1)) (h : ∀ x ∈ z.support, R.Good x) (hz : X.d k z = 0) :
    ∀ᶠ q in atTop, Y.d k (R.run (k+1) q z) = 0 := by
  filter_upwards [R.commutes z h] with q hq
  rw [hq,hz,map_zero]

lemma zero_of_bounds {A : Type} [AddCommGroup A] (w : Y.simplex k → A)
    (hw : Strip.Cocycle Y w) (hg : ∀ x : X.simplex (k+1), R.Good x)
    {z : X.Ch k} (h : ∃ b, X.d k b = z) :
    ∀ᶠ q in atTop, pair Y w (R.run k q z) = 0 := by
  obtain ⟨b,rfl⟩ := h
  filter_upwards [R.commutes b (fun x _ => hg x)] with q hq
  rw [← hq]
  exact hw.boundary _

lemma run_link {U : Obj} (L : Reader Z U) (a : Z.simplex k) (b : X.simplex k)
    (D : U.Ch k →ₗ[ℤ] Y.Ch k)
    (h : Near (fun v : Probe k k => D (U.gen (L.read a v)) = Y.gen (R.read b v))) :
    ∀ᶠ q in atTop, D (L.run k q (Z.gen a)) = R.run k q (X.gen b) := by
  have e := sumAt_eq (F := D.toAddMonoidHom ∘ (fun v => U.gen (L.read a v)))
    (G := fun v => Y.gen (R.read b v)) h
  filter_upwards [e] with q hq
  rw [run_gen,run_gen]
  rw [← sumAt_hom] at hq
  exact hq

end Reader

def reader (f : Affine X) : Reader X X := ⟨fun x v => f.read v x⟩

lemma run_reader (f : Affine X) (q : ℕ) (z : X.Ch k) :
    (reader f).run k q z = f.divide k q z := by
  apply Obj.on_support
  intro x _
  rw [Reader.run_gen,Affine.divide_gen]
  rfl

end FiniteOrderTools.FiniteGerms.Above
