import FiniteDirect.CylinderPlot

/-! The affine maps used for an integral prism have a missing spatial vertex. -/
noncomputable section
namespace FiniteDirect.Recovery.Cylinder
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff unitInterval

variable [FiniteDirect.Regularity] {n k j m : ℕ}

def Miss (v : Fin (j+1) → Fin (k+2) × Bool) : Prop :=
  ∃ i, ∀ a, (v a).1 ≠ i

structure Sweep (k : ℕ) where
  run : ∀ {j : ℕ} (v : Fin (j+1) → Fin (k+2) × Bool), Miss v → C(Δ j,X k)
  smooth : ∀ {j : ℕ} (v : Fin (j+1) → Fin (k+2) × Bool) (hv : Miss v), Smooth (run v hv)
  natural : ∀ {m j : ℕ} (v : Fin (j+1) → Fin (k+2) × Bool) (hv : Miss v)
    (w : Fin (m+1) → Fin (j+1)) (hw : Miss (v ∘ w)) (x : Δ m),
    run (v ∘ w) hw x = run v hv (stdSimplex.map w x)
  endpoint : ∀ (c : Bool) (i : Fin (k+2)) (h : Miss (fun a => (i.succAbove a,c))),
    run (fun a => (i.succAbove a,c)) h = sideFace c i

structure Assign (u : Family n k) where
  app : ∀ {j : ℕ} (f : C(Δ j,X k)), Smooth f → Cell n j
  natural : ∀ {m j : ℕ} (f : C(Δ j,X k)) (hf : Smooth f)
    (w : Fin (m+1) → Fin (j+1)) (g : C(Δ m,X k)) (hg : Smooth g)
    (_ : ∀ x, g x = f (stdSimplex.map w x)), Box.pull w (app f hf) = app g hg
  endpoint : ∀ (c : Bool) (i : Fin (k+2)) (h : Smooth (sideFace c i)),
    app (sideFace c i) h = u c i

end FiniteDirect.Recovery.Cylinder
