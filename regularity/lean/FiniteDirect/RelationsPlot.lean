import FiniteDirect.RelationsData
import FiniteDirect.CylinderPrismData

/-! Relative plots on a finite simplex family and its marked collars. -/
noncomputable section
namespace FiniteDirect.Recovery.Relations
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff unitInterval

variable {J ι : Type} {n k j : ℕ} {B : Board J ι k}

def start (k : ℕ) (y : J → ℝ) : Space J ι k := (y,0,0)

def collar (c : ι) (y : J → ℝ) (t : I) (x : Edge k) : Space J ι k :=
  ((1-t.val) • y, t.val • axis c, t.val • x.val.val)

def data (T : X B × X B × Model n → Model n) (f : C(Δ j,X B)) : Data n j :=
  fun a b z => T (f a,f b,z)

def sideFace (B : Board J ι k) (c : ι) (i : Fin (k+2)) : C(Δ k,X B) :=
  ⟨fun a => inc B c (facePoint i a), (inc B c).continuous.comp
    ((cover k).continuous.comp (continuous_const.prodMk continuous_id))⟩

variable [FiniteDirect.Regularity] [Fintype J] [Fintype ι]

def Smooth (f : C(Δ j,X B)) : Prop :=
  ∃ F : Parameters j → Space J ι k, ContDiff ℝ FiniteDirect.order F ∧
    ∀ x : Δ j, F x.val = coord (f x)

structure Assign (B : Board J ι k) (u : Family ι n k) where
  app : ∀ {j : ℕ} (f : C(Δ j,X B)), Smooth f → Cell n j
  natural : ∀ {m j : ℕ} (f : C(Δ j,X B)) (hf : Smooth f)
    (w : Fin (m+1) → Fin (j+1)) (g : C(Δ m,X B)) (hg : Smooth g)
    (_ : ∀ x, g x = f (stdSimplex.map w x)), Box.pull w (app f hf) = app g hg
  endpoint : ∀ (c : ι) (i : Fin (k+2)) (h : Smooth (sideFace B c i)),
    app (sideFace B c i) h = u c i

open Cylinder (Miss) in
structure Sweep (B : Board J ι k) (c : ι) (f : Fin (k+2) → Parameters k → J → ℝ) where
  run : ∀ {j : ℕ} (v : Fin (j+1) → Fin (k+2) × Bool), Miss v → C(Δ j,X B)
  smooth : ∀ {j : ℕ} (v : Fin (j+1) → Fin (k+2) × Bool) (hv : Miss v), Smooth (run v hv)
  natural : ∀ {m j : ℕ} (v : Fin (j+1) → Fin (k+2) × Bool) (hv : Miss v)
    (w : Fin (m+1) → Fin (j+1)) (hw : Miss (v ∘ w)) (x : Δ m),
    run (v ∘ w) hw x = run v hv (stdSimplex.map w x)
  initial : ∀ (i : Fin (k+2)) (h : Miss (fun a => (i.succAbove a,false))) (x : Δ k),
    coord (run (fun a => (i.succAbove a,false)) h x) = start k (f i x.val)
  terminal : ∀ (i : Fin (k+2)) (h : Miss (fun a => (i.succAbove a,true))),
    run (fun a => (i.succAbove a,true)) h = sideFace B c i

end FiniteDirect.Recovery.Relations
