import FirstOrder.GAffine
import FirstOrder.GMesh
import FirstOrder.GTime
import Disproof.GSubdivision

/-!
# One subdivision step for the vertical telescope

The new cycle meets the next dyadic bound. Its prism only uses affine
restrictions of the current cycle and hence keeps the current bound.
-/
noncomputable section
namespace HTFirst.Time
open FiniteOrderTools Strip

/-- Every term of the subdivision homotopy inherits the source size. -/
theorem track_size {n k : ℕ} {I : Type} (i l : ℕ) (z : (obj n I).Ch k)
    (hs : ∀ T ∈ z.support, Size i T) :
    ∀ T ∈ ((affine n I).track k l z).support, Size i T := by
  let P : ∀ {j : ℕ}, (obj n I).simplex j → Prop := fun {_} T => Size i T
  have hp : ∀ {m j : ℕ} {T : (obj n I).simplex j}, P T →
      ∀ v : Strip.V m → AffinePlot.Point j, P ((affine n I).read v T) := by
    intro m j T hT v
    rcases hT with h|h
    · exact Or.inl h
    · exact Or.inr fun s => read_bound v T s (h s)
  have ht := HTNegative.Reverse.track_supported (affine n I) P hp z hs l
  exact fun _ hx => ht hx

/-- The negative track has boundary equal to the current cycle minus its refinement. -/
theorem refine_step {n p : ℕ} {I : Type} (i : ℕ) (z : (obj n I).Ch (p+1))
    (hc : (obj n I).d p z = 0) (hs : ∀ T ∈ z.support, Size i T) :
    ∃ (y : (obj n I).Ch (p+1)) (w : (obj n I).Ch (p+2)),
      (obj n I).d p y = 0 ∧ (∀ T ∈ y.support, Size (i+1) T) ∧
      (obj n I).d (p+1) w = z-y ∧ (∀ T ∈ w.support, Size i T) := by
  obtain ⟨l,hl⟩ := divide_bound z ((1/2 : ℝ)^(i+1)) (by positivity)
  let A := affine n I
  refine ⟨A.divide (p+1) l z, -A.track (p+1) l z, ?_, ?_, ?_, ?_⟩
  · rw [A.divide_d, hc, map_zero]
  · exact fun T hT => Or.inr (hl T hT)
  · have ht := A.track_d z l
    rw [hc, map_zero, add_zero] at ht
    rw [map_neg, ht, neg_sub]
  · rw [Finsupp.support_neg]
    exact track_size i l z hs

end HTFirst.Time
