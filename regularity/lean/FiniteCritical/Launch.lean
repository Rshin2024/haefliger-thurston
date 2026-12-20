import FiniteCritical.LaunchSobolev
import FiniteCritical.LaunchGap
import FiniteCritical.SpectralComplex
import FiniteCritical.AverageDescent

/-!
# Integral reduction from the unit ball

The only external hypothesis is a restricted spectral gap for the explicit
projective matrix representation. The projective chart, weighted pullback,
small supported actors, interpolation, choice of word, and estimates are internal.
-/
noncomputable section
namespace Critical.Launch
open MeasureTheory Spectral

variable {r : ℕ}

/-- The full sum of the squared operator-norm integrals through r satisfies (7). -/
theorem start_all (I : Type) [Fintype I] [Nonempty I] (hr : 1 ≤ r)
    (hgap : BISGInput (MatGroup.representation (volume : Measure (EuclideanSpace ℝ I)))) :
    Full (EuclideanSpace ℝ I) volume r := by
  apply of_jet I hr
  intro C₀ hC₀
  exact Average.descentJet (MatGroup.affineChart volume) hgap hr hC₀

/-- API for the top derivative bound used by the concentration step. -/
theorem start (I : Type) [Fintype I] [Nonempty I] (hr : 1 ≤ r)
    (hgap : BISGInput (MatGroup.representation (volume : Measure (EuclideanSpace ℝ I)))) :
    Ready (EuclideanSpace ℝ I) volume r :=
  (start_all I hr hgap).ready

/-- The finite-set formulation with complex-valued half densities. -/
theorem start_complex (I : Type) [Fintype I] [Nonempty I] (hr : 1 ≤ r)
    (hgap : MatGroup.ComplexGap (volume : Measure (EuclideanSpace ℝ I))) :
    Ready (EuclideanSpace ℝ I) volume r :=
  start I hr (MatGroup.gap_of_complex _ hgap)

/-- A restricted gap supplied on another group of projective parameters
can be used with local matrix representatives near the identity. -/
theorem start_of_lifts (I : Type) [Fintype I] [Nonempty I] (hr : 1 ≤ r)
    {G : Type*} [Group G] [TopologicalSpace G]
    {σ : G →* ((Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ I))) →L[ℝ]
      (Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ I))))}
    (hgap : BISGInput σ)
    (h : ∀ U ∈ nhds (1 : MatGroup (EuclideanSpace ℝ I)), ∀ᶠ b in nhds (1 : G),
      ∃ a ∈ U, MatGroup.representation volume a = σ b) :
    Ready (EuclideanSpace ℝ I) volume r :=
  start I hr (gap_of_local_lifts hgap h)

end Critical.Launch
