import FirstOrder.LPermCore
import FirstOrder.LSpatial

/-!
# Realizing a controlled displacement by a path of spatial permutations

Inverting the spacetime map keeps the inverse jointly C¹ even where
one has no global compactness in the time coordinate.
-/
noncomputable section
namespace HTFirst.Local

open FiniteTransport Filter Equiv FiniteOrderTools
open scoped ContDiff

/-- Each displacement family realizes an actor on all real times, with
cofinite derivative control for the forward and inverse maps uniformly in time. -/
theorem realize {n : ℕ} {I : Type} (U : Move n I) :
    ∃ A : Actor n I, ∀ i t x, A.path i t x = x + U.f i (t,x) := by
  choose P hP smooth back using fun i =>
    Spacetime.exists_perm (U.f i) (U.regular i) ((U.bounded i).size (U.regular i))
  have forwards (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ i in cofinite, Rapid.Size (Critical.Pack.disp (P i)) 1 ε := by
    filter_upwards [U.decays ε hε] with i hi
    rw [hP]
    exact hi.size (U.regular i)
  refine ⟨⟨fun i t => Spacetime.slice (hP i) t, ?_, ?_, ?_, ?_, ?_⟩,
    fun i t x => Spacetime.slice_apply (hP i) t x⟩
  · intro i
    apply Equiv.ext
    intro x
    rw [Spacetime.slice_apply, U.start, add_zero]
    rfl
  · intro i
    obtain ⟨R,hR⟩ := U.support i
    refine ⟨R,?_⟩
    intro t x hx
    rw [Spacetime.slice_apply,hR t x hx,add_zero]
  · exact fun i => (smooth i).snd
  · exact fun i => (back i).snd
  · intro ε hε
    filter_upwards [forwards ε hε, Spacetime.inverse_decays P smooth forwards ε hε]
      with i hf hi
    intro t
    exact ⟨near_of_size hf (smooth i) t, near_of_size hi (back i) t⟩

end HTFirst.Local
