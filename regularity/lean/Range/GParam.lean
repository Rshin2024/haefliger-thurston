import Range.RNative
import FirstOrder.GMesh

/-!
# Reading the parameter of a native cell

The ambient barycentric vector vanishes in every direction omitted by
the native flag. Selecting its active coordinates preserves mass and
does not increase distances. Reinserting zeros recovers the ambient
vector, which makes the restriction identity independent of the choice
of parent flag.
-/
noncomputable section
namespace HTRange.R.Cell
open FiniteTransport
open FiniteOrderTools.AffinePlot

variable {p B k m : ℕ}

private theorem off_mask (c : Cell p B k) (t : Δ k) (d : Fin (p+2))
    (hd : d ∉ Set.range c.γ.dim) : (bary c.v t).val d = 0 := by
  rw [bary_at c.v t d]
  apply Finset.sum_eq_zero
  intro i _
  have he : (c.v i).val d = 0 := by
    by_contra hn
    exact hd (c.supported i d hn)
  rw [he, mul_zero]

/-- Read the active coordinates in the order of the native flag. -/
def param (c : Cell p B k) (t : Δ k) : Δ c.h := by
  refine ⟨fun j => (bary c.v t).val (c.γ.dim j), fun j => positive _ _, ?_⟩
  rw [← weights (bary c.v t)]
  exact Fintype.sum_of_injective c.γ.dim c.dim_injective _ _
    (off_mask c t) (fun _ => rfl)

theorem param_apply (c : Cell p B k) (t : Δ k) (j : Fin (c.h+1)) :
    (c.param t).val j = (bary c.v t).val (c.γ.dim j) := rfl

theorem param_cont (c : Cell p B k) : Continuous c.param := by
  have hc : Continuous (fun t : Δ k => (bary c.v t).val) :=
    (interpolate c.v).continuous.comp continuous_subtype_val
  exact Continuous.subtype_mk (continuous_pi fun j =>
    (continuous_apply (c.γ.dim j)).comp hc) _

/-- Reinsert the omitted coordinates as zeros in the common ambient simplex. -/
theorem param_embed (c : Cell p B k) (t : Δ k) :
    stdSimplex.map c.γ.dim (c.param t) = bary c.v t := by
  apply Subtype.ext
  funext d
  change FunOnFinite.linearMap ℝ ℝ c.γ.dim (c.param t).val d = _
  rw [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]
  by_cases hd : d ∈ Set.range c.γ.dim
  · obtain ⟨j,rfl⟩ := hd
    simp [c.dim_injective.eq_iff, param_apply]
  · have hn (j) : c.γ.dim j ≠ d := fun e => hd ⟨j,e⟩
    simp [hn, c.off_mask t d hd]

private theorem map_inj (c : Cell p B k) :
    Function.Injective (stdSimplex.map (S := ℝ) c.γ.dim) := by
  let l := Function.invFun c.γ.dim
  have hl : l ∘ c.γ.dim = id := funext (Function.leftInverse_invFun c.dim_injective)
  have e : Function.LeftInverse (stdSimplex.map l) (stdSimplex.map (S := ℝ) c.γ.dim) := by
    intro x
    rw [stdSimplex.map_comp_apply, hl, stdSimplex.map_id_apply]
  exact e.injective

/-- Reading a face in its own coordinates, then inserting it into its parent,
agrees exactly with first restricting the parameter of the parent. -/
theorem param_sub (c : Cell p B k) (e : Fin (m+1) ↪o Fin (k+1)) (t : Δ m) :
    stdSimplex.map (c.pick e) ((c.sub e).param t) = c.param (stdSimplex.map e t) := by
  apply c.map_inj
  have hd : c.γ.dim ∘ c.pick e = (c.sub e).γ.dim := funext (c.dim_pick e)
  rw [stdSimplex.map_comp_apply, hd, param_embed, param_embed]
  rw [← FiniteTransport.Box.bary_vertex e t, bary_comp c.v (corner ∘ e) t]
  simp only [Function.comp_apply, bary_corner]
  rfl

/-- The strict diameter bound passes from the vertex list to all readings. -/
theorem spread (c : Cell p B k) {η : ℝ}
    (h : ∀ i j, dist (c.v i).val (c.v j).val < η) (s t : Δ k) :
    dist (c.param s) (c.param t) < η := by
  have hb := HTFirst.Time.bary_dist c.v h s t
  change dist (c.param s).val (c.param t).val < η
  refine lt_of_le_of_lt ((dist_pi_le_iff dist_nonneg).mpr ?_) hb
  intro j
  exact dist_le_pi_dist (bary c.v s).val (bary c.v t).val (c.γ.dim j)

end HTRange.R.Cell
