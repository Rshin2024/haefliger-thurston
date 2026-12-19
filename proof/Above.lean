import AboveEnds

/-!
# Upper-range implication from spatial-cube acyclicity

Test a sphere in the first possibly nonzero homotopy degree against
its fundamental cycle. The comparison is made on finitely many
sufficiently small affine probes, including those in a filling.
-/
noncomputable section
namespace HaefligerThurston.Geometric.Above
open Hur.SphereGlue Strip
open SmoothTransport.Box (obj unitRegion)
open scoped Topology

theorem kill {n k : ℕ} (hk : 2 ≤ k) (h : Acyclic (obj (unitRegion n)) (2*n))
    (hu : k ≤ 2*n) (low : ∀ i < k, Subsingleton (π_ i (Framed n) (basepoint n)))
    (rep : ∀ f : C(Edge k,Framed n), ∃ m, ∃ d : FramedCover n m (Edge k),
      Nonempty (Thick d) ∧ f.Homotopic d.realize)
    (real : ∀ {m} {d : FramedCover n m (Edge k)}, ∀ t : Thick d, Nonempty (Transport t)) :
    Subsingleton (π_ k (Framed n) (basepoint n)) := by
  apply detect hk low
  intro f
  obtain ⟨m,d,⟨t⟩,e⟩ := rep f
  obtain ⟨p⟩ := real t
  cases k with
  | zero => omega
  | succ k => exact invisible_homotopic e (p.invisible h hu)

end HaefligerThurston.Geometric.Above
