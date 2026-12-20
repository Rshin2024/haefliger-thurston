import FourierSeedLevels
/-!
# Simultaneous smooth towers on a tail, with the prescribed compression levels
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

open Filter Real Bootstrap.Diagonal
open scoped Topology
variable [DecidableEq ι] [Nonempty ι] {Z : Prefix.Phase.Frame ι} {v : Pass.Solution Z}
    {b : ℕ→ℕ} {z : ℕ→Normal (Actual ι)} {f : ℕ→Set (Lifts ι)} {cap : ℕ}


structure Result (v : Pass.Solution Z) (b : ℕ→ℕ) (z : ℕ→Normal (Actual ι)) (m : ℕ) where
  input : Series v b z m
  levels : Levels input.trace.family
  prescribed : ∀ᶠ j in atTop, levels.ρ (Tower.start j) = b j
  verified : Gauge.Verified input.trace
  bounds : ∀ j, Diagram.BoundsInLimit (input.trace.path j) (z j)
  price : Assembly.Rates.Cost levels.weight.val (fun q => (Gauge.cost input.trace q:ℝ))
  axes : ∃ K : Row ℕ→ℝ, Assembly.Rates.Cost levels.weight.val K ∧
    ∀ q a, ∀ i∈(input.trace.frame q).axes a, ‖i‖ ≤ K q

theorem arrays (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (d : ℕ) (hd : 0<d) (hc : d≤Fintype.card ι) :
    ∃ v : Pass.Solution (Prefix.Phase.standard ι), v.plan.d=d ∧
    ∀ (m : ℕ) (b : ℕ→ℕ), Tendsto b atTop atTop →
    ∀ f : ℕ→Set (Lifts ι), Small b f →
    ∀ z : ℕ→Normal (Actual ι), (∀ j, Terms (simplex (f j) d) m (z j)) →
    (∀ j, (Refinement.Tuples.translations _).q (Tuples.d _ (z j))=0) →
    ∃ r : ℕ, Nonempty (Result v (tail b r) (tail z r) m) := by
  obtain ⟨_,_,h⟩ := complete ι d hd hc
  obtain ⟨v,e,_⟩ := h 0 le_rfl
  refine ⟨v,e,?_⟩
  intro m b hb f hf z hz hy
  rw [←e] at hz
  obtain ⟨r,⟨u⟩⟩ := simultaneous v (by omega) hb hf hz hy
  obtain ⟨l,a⟩ := u.levels
  exact ⟨r,⟨u,l,a,u.verified,u.telescope,u.trace.cost l,u.trace.axis_cost u.empty l⟩⟩

#print axioms arrays
#check arrays

end HaefligerThurston.Fourier.Tower.Seed
