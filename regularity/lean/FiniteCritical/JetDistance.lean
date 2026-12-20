import FiniteCritical.ControlBounds

/-!
# The concrete norm in the fixed-entry statement

Use the supremum over pairs consisting of a spatial point and an order
between zero and r. Joint boundedness follows from regularity and support.
-/

noncomputable section
namespace Critical

open Equiv Metric Filter
open FiniteOrderTools.Rapid
open scoped Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r : ℕ} {R a : ℝ} {f : Perm E}

def jetValues (r : ℕ) (f : Perm E) : Set ℝ :=
  Set.range fun p : E × Fin (r+1) =>
    ‖iteratedFDeriv ℝ p.2.val ((f : E → E)-id) p.1‖

def displacement (r : ℕ) (f : Perm E) : ℝ := sSup (jetValues r f)

lemma values_bound (h : Size ((f:E → E)-id) r a) :
    ∀ z ∈ jetValues r f, z ≤ a := by
  rintro z ⟨⟨x,k⟩,rfl⟩
  exact h x k.val (Nat.le_of_lt_succ k.isLt)

lemma displacement_le (h : Size ((f:E → E)-id) r a) :
    displacement r f ≤ a :=
  csSup_le (Set.range_nonempty _) (values_bound h)

lemma Small.le (h : Small r R a f) : displacement r f ≤ a :=
  displacement_le h.size

lemma size_at_displacement (hb : BddAbove (jetValues r f)) :
    Size ((f:E → E)-id) r (displacement r f) := by
  intro x k hk
  exact le_csSup hb ⟨(x,⟨k,Nat.lt_succ_of_le hk⟩),rfl⟩

lemma bounded_jets [ProperSpace E]
    (hs : Shift.Supported (closedBall (0:E) R) f) (hc : ContDiff ℝ r (f:E→E)) :
    BddAbove (jetValues r f) := by
  let d := (f:E→E)-id
  have hd : ContDiff ℝ r d := hc.sub contDiff_id
  have bound (k : Fin (r+1)) :
      ∃ C, ∀ x ∈ closedBall (0:E) R, ‖iteratedFDeriv ℝ k.val d x‖ ≤ C :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (hd.continuous_iteratedFDeriv (m:=k.val)
        (by exact_mod_cast Nat.le_of_lt_succ k.isLt)).continuousOn
  choose b hb using bound
  obtain ⟨C,hC⟩ := (Set.finite_range b).exists_le
  refine ⟨max 0 C,?_⟩
  rintro z ⟨⟨x,k⟩,rfl⟩
  by_cases h : x ∈ closedBall (0:E) R
  · exact (hb k x h).trans ((hC _ ⟨k,rfl⟩).trans (le_max_right _ _))
  · have he : d =ᶠ[𝓝 x] 0 := (isClosed_closedBall.isOpen_compl.eventually_mem h).mono
      (fun y hy => sub_eq_zero.mpr (hs y hy))
    exact (vanished he k.val k.val le_rfl).trans (le_max_left ..)

lemma small_exact [ProperSpace E] (hs : Shift.Supported (closedBall (0:E) R) f)
    (hc : ContDiff ℝ r (f:E→E)) (hi : ContDiff ℝ r (f.symm:E→E)) :
    Small r R (displacement r f) f :=
  ⟨hs,hc,hi,size_at_displacement (bounded_jets hs hc)⟩

end Critical
