import FiniteCritical.ExtendSplice
import FiniteCritical.GridSum
import FiniteCritical.CoverActiveDefs

/-!
# The two polynomial comparisons on the Whitney grid

At each point of the open set a low-degree comparison bounds the top
derivative. A separate, full-degree comparison gives all boundary jets.
All constants below are independent of the number of cells and the set.
-/

noncomputable section
namespace Critical.Extend

open Equiv Set Metric MeasureTheory
open Critical.Overlap Critical.GridBuild Critical.Reproduce
open FiniteOrderTools
open scoped ContDiff

variable {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {I : Type*} {E : Set X} {r M : ℕ} {K A C R : ℝ}
    {f : X → X} {P : Grid I E r M K}

/-- The local input field for each cell. -/
def fields (P : Grid I E r M K) (W : Kernel μ r) (f : X → X) (q : I) : X → X :=
  W.S (P.side q) f

omit [BorelSpace X] in
theorem fields_regular (P : Grid I E r M K) (W : Kernel μ r)
    (hf : ContDiff ℝ r f) (q : I) : ContDiff ℝ r (fields P W f q) :=
  (W.smooth (P.positive q) hf.continuous).of_le (by simp)

/-- The constant 1 includes the exterior estimate in the same bound. -/
def amplification (W : Kernel μ r) (M : ℕ) (K : ℝ) :=
  1 + blendCost r M K * Cover.cost W

omit [BorelSpace X] in
theorem cover_cost_nonneg (W : Kernel μ r) : 0 ≤ Cover.cost W := by
  have h := zero_lt_one.trans_le W.one_le
  unfold Cover.cost
  positivity

omit [BorelSpace X] in
theorem amplification_ge (W : Kernel μ r) (M : ℕ) (hK : 0 ≤ K) :
    1 ≤ amplification W M K :=
  le_add_of_nonneg_right (mul_nonneg (blendCost_nonneg _ _ hK) (cover_cost_nonneg W))

variable [Nontrivial X]

omit [BorelSpace X] in
theorem little_from_matching (W : Kernel μ r) (hg : Regular P) (hf : ContDiff ℝ r f)
    (hm : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ E, depth E x < δ →
      ∃ a : X → X, ContDiff ℝ ∞ a ∧
        (∀ j ≤ r, iteratedFDeriv ℝ j a x = iteratedFDeriv ℝ j f x) ∧
        Cover.ActiveBound P W f a x η) :
    Little E (f-blend P (fields P W f)) r := by
  intro η hη
  have hB := blendCost_nonneg r M (zero_le_one.trans P.constant)
  let t := η / (blendCost r M K+1)
  have ht : 0 < t := by unfold t; positivity
  have heu : blendCost r M K * t ≤ η := by
    have hs : (blendCost r M K+1) * t = η := mul_div_cancel₀ _ (by positivity)
    linarith
  obtain ⟨δ,hδ,h⟩ := hm t ht
  refine ⟨δ,hδ,?_⟩
  intro x hx hd j hj
  obtain ⟨a,ha,hj',hb⟩ := h x hx hd
  exact (hg.blend_match (fields_regular P W hf) hf (ha.of_le (by simp)) hx ht.le hj' hb j hj).trans
    (mul_le_mul_of_nonneg_right heu (pow_nonneg (depth_nonneg E x) _))

omit [BorelSpace X] in
theorem top_from_low (W : Kernel μ r) (hg : Regular P) (hf : ContDiff ℝ r f)
    (hA : 0 ≤ A)
    (hl : ∀ x ∈ E, ∃ a : X → X, ContDiff ℝ ∞ a ∧
      (∀ z, iteratedFDeriv ℝ r a z = 0) ∧ Cover.ActiveBound P W f a x (Cover.cost W * A)) :
    ∀ x ∈ E, ‖iteratedFDeriv ℝ r (blend P (fields P W f)) x‖ ≤ amplification W M K * A := by
  intro x hx
  obtain ⟨a,ha,ht,hlocal⟩ := hl x hx
  have ht' := hg.blend_top (fields_regular P W hf) (ha.of_le (by simp)) hx
    (mul_nonneg (cover_cost_nonneg W) hA) (ht x) hlocal
  exact ht'.trans (by unfold amplification; rw [add_mul,one_mul,mul_assoc]; exact le_add_of_nonneg_left hA)

end Critical.Extend
