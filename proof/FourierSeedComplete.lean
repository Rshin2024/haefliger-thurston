import FourierSeedTower
import HigherRealTorusOffer
/-!
# The actual simultaneous paired-resolution theorem for individual input cycles
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Seed
open Finsupp hiding some
open Wall Wall.Tuples.Tensor Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Paired
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open scoped Classical
variable {ι : Type} [Fintype ι] {k n d p m r L : ℕ}
    {U : Set (Lifts ι)} {x : Normal (Actual ι)} {y : Col Unit (Actual ι)}
    {T δ : ℝ}

open Real Filter Prefix.Phase
variable [DecidableEq ι] [Nonempty ι]

theorem complete (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (d : ℕ) (hd : 0<d) (h : d≤Fintype.card ι) :
    ∃ α : ℝ, 0<α ∧ ∀ W : ℝ, 0≤W →
      ∃ v : Pass.Solution (standard ι), v.plan.d=d ∧ v.plan.α=α ∧ v.plan.W₀=W+1 ∧
      ∀ᶠ T : ℝ in atTop, ∀ (cap m : ℕ), v.parameters.r₀ ≤ cap → (m:ℝ)≤exp (W*T) →
      ∀ x : Normal (Actual ι),
      Terms (simplex (source ι α T v.parameters.r₀) d) m x →
      (Refinement.Tuples.translations _).q (Tuples.d _ x)=0 →
      Nonempty (Launch v T cap m x) :=
  automatic (standard ι) hd h TorusCalc.readout

#print axioms complete
#check complete

end HaefligerThurston.Fourier.Tower.Seed
