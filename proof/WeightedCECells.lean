import WeightedCEModule

/-! Equivariance, square zero, and homogeneous modules for the tensor row. -/

namespace HaefligerThurston.WeightedCE.Tensor
noncomputable section
open ExteriorAlgebra
open scoped TensorProduct

variable {L : Type} [LieRing L] [LieAlgebra ℚ L]
variable {P B : Submodule ℚ L} {i p : ℕ} {z : Chains L} {u : E L} {v : T L}

lemma boundary_front (x : L) (z : Chains L) :
    boundary (front x z) = diag x z - front x (boundary z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => rw [front_tmul,boundary_cons]
  | add _ _ ha hb => simp only [map_add,ha,hb]; abel

lemma boundary_diag_pair (x : L) (u : E L) (v : T L) :
    boundary (diag x (u ⊗ₜ[ℚ] v)) = diag x (boundary (u ⊗ₜ[ℚ] v)) := by
  induction u using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [diag_tmul,act_scalar,TensorProduct.zero_tmul,zero_add,boundary_scalar,boundary_scalar,map_zero]
  | add _ _ ha hb => simp only [TensorProduct.add_tmul,map_add,ha,hb]
  | ι_mul u y ih =>
    rw [← front_tmul,diag_front,map_add,boundary_front,boundary_front,ih,
      boundary_front,map_sub,diag_diag x y,diag_front]
    abel

theorem boundary_diag (x : L) (z : Chains L) :
    boundary (diag x z) = diag x (boundary z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => exact boundary_diag_pair x u v
  | add _ _ ha hb => simp only [map_add,ha,hb]

theorem boundary_sq (z : Chains L) : boundary (boundary z) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ ha hb => simp only [map_add,ha,hb,add_zero]
  | tmul u v =>
    induction u using CliffordAlgebra.left_induction with
    | algebraMap r => rw [boundary_scalar,map_zero]
    | add _ _ ha hb => simp only [TensorProduct.add_tmul,map_add,ha,hb,add_zero]
    | ι_mul u x ih =>
      rw [boundary_cons,map_sub,boundary_diag,boundary_front,ih,map_zero,sub_zero,sub_self]

def cell (P B : Submodule ℚ L) (i p : ℕ) :=
  Submodule.span ℚ {z : Chains L | ∃ u ∈ W P i, ∃ v ∈ power B p, z = u ⊗ₜ[ℚ] v}

lemma in_cell (hu : u ∈ W P i) (hv : v ∈ power B p) : u ⊗ₜ[ℚ] v ∈ cell P B i p :=
  Submodule.subset_span ⟨u,hu,v,hv,rfl⟩

variable {A : Type} [AddCommGroup A] [Module ℚ A]

lemma cell_map (f : Chains L →ₗ[ℚ] A) {R : Submodule ℚ A} (hz : z ∈ cell P B i p)
    (h : ∀ u ∈ W P i, ∀ v ∈ power B p, f (u ⊗ₜ[ℚ] v) ∈ R) :
    f z ∈ R := by
  refine show z ∈ R.comap f from Submodule.span_le.mpr ?_ hz
  rintro _ ⟨u,hu,v,hv,rfl⟩
  exact h _ hu _ hv

lemma cell_eq (f g : Chains L →ₗ[ℚ] A) (hz : z ∈ cell P B i p)
    (h : ∀ u ∈ W P i, ∀ v ∈ power B p, f (u ⊗ₜ[ℚ] v) = g (u ⊗ₜ[ℚ] v)) :
    f z = g z := by
  apply sub_eq_zero.mp
  refine cell_map (f-g) (R := ⊥) hz ?_
  intro _ hu _ hv
  rw [Submodule.mem_bot,LinearMap.sub_apply,h _ hu _ hv,sub_self]

lemma front_cell {x : L} (hx : x ∈ P) (hz : z ∈ cell P B i p) :
    front x z ∈ cell P B (i+1) p := by
  refine cell_map (front x) hz ?_
  intro _ hu _ hv
  rw [front_tmul]
  exact in_cell (cons_mem hx hu) hv

lemma diag_cell (S : Semidirect P B) {x : L} (hx : x ∈ P) (hz : z ∈ cell P B i p) :
    diag x z ∈ cell P B i p := by
  refine cell_map (diag x) hz ?_
  intro _ hu _ hv
  rw [diag_tmul]
  exact Submodule.add_mem _ (in_cell (S.act_P hx hu) hv) (in_cell hu (action_mem S.ideal _ hv))

lemma boundary_bottom (hz : z ∈ cell P B 0 p) : boundary z = 0 := by
  refine cell_eq boundary 0 hz ?_
  intro u hu v _
  rw [W_zero] at hu
  obtain ⟨r,rfl⟩ := Submodule.mem_one.mp hu
  exact boundary_scalar r v

lemma boundary_cell (S : Semidirect P B) (hz : z ∈ cell P B (i+1) p) :
    boundary z ∈ cell P B i p := by
  induction i generalizing z with
  | zero =>
    refine cell_map boundary hz ?_
    intro u hu v hv
    refine W_succ_induction hu ?_ ?_
    · intro x hx w hw
      have e := in_cell hw hv
      rw [boundary_cons,boundary_bottom e,map_zero,sub_zero]
      exact diag_cell S hx e
    · intro _ _ ha hb
      rw [TensorProduct.add_tmul,map_add]; exact Submodule.add_mem _ ha hb
  | succ i ih =>
    refine cell_map boundary hz ?_
    intro u hu v hv
    refine W_succ_induction hu ?_ ?_
    · intro x hx w hw
      have e := in_cell hw hv
      rw [boundary_cons]
      exact Submodule.sub_mem _ (diag_cell S hx e) (front_cell hx (ih e))
    · intro _ _ ha hb
      rw [TensorProduct.add_tmul,map_add]; exact Submodule.add_mem _ ha hb

end
end HaefligerThurston.WeightedCE.Tensor
