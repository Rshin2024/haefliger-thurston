import Orbit.GFailure
import Orbit.GSpheres
import FiniteDirect.Nonextension

/-! # A round sphere that does not extend across its ball -/
noncomputable section
namespace HTOrbit.G

/-- No hypothesis about the first nonzero degree is needed for this obstruction. -/
theorem obstruction_sphere {d : Shape}
    (h : HTNegative.Reverse.ManyCycles (joint d) (d.p-1)) :
    ∃ i : ℕ, d.n+1 < i ∧ i ≤ 2*d.n ∧
      ∃ f : C(Sph.Round i, Space d), ¬ ∃ g : C(Sph.ClosedBall i, Space d),
        ∀ z : Sph.Round i, g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩ = f z := by
  let _ := reg d
  let x : Space d := PlainFiniteHaefliger.basepoint d.n
  obtain ⟨i,hi,hu,hne⟩ := failure h x
  exact ⟨i,hi,hu,FiniteDirect.nonextension (by omega : 0 < i) x hne⟩

end HTOrbit.G
