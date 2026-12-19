import WeightedCECells

/-!
# Separating the two exterior factors of a semidirect product

The splitting is constructed by a fold into the rational tensor product
of exterior algebras. The involution on the first factor accounts for
the sign of a supported slot inserted ahead of polynomial slots.
-/

namespace HaefligerThurston.WeightedCE.Tensor
noncomputable section
open ExteriorAlgebra
open scoped TensorProduct

variable {L : Type} [LieRing L] [LieAlgebra ℚ L]
  {P B : Submodule ℚ L} {i p : ℕ} {w : E L}

abbrev Double (L : Type) [LieRing L] [LieAlgebra ℚ L] := E L ⊗[ℚ] E L

variable (S : Semidirect P B)

def both (x : L) : Double L →ₗ[ℚ] Double L :=
  TensorProduct.map (Grading.leftMul (ι ℚ (x-S.proj x))) LinearMap.id +
  TensorProduct.map σ.toLinearMap (Grading.leftMul (ι ℚ (S.proj x)))

lemma both_pair (x : L) (u v : E L) :
    both S x (u ⊗ₜ[ℚ] v) = (ι ℚ (x-S.proj x) * u) ⊗ₜ[ℚ] v +
      (σ u) ⊗ₜ[ℚ] (ι ℚ (S.proj x) * v) := by
  rw [both,LinearMap.add_apply,TensorProduct.map_tmul,TensorProduct.map_tmul]
  rfl

def bothStep : L →ₗ[ℚ] Double L →ₗ[ℚ] Double L where
  toFun := both S
  map_add' := by
    intro x y
    apply TensorProduct.ext'
    intro u v
    rw [LinearMap.add_apply,both_pair,both_pair,both_pair,map_add,add_sub_add_comm,
      map_add,map_add,add_mul,add_mul,TensorProduct.add_tmul,TensorProduct.tmul_add]
    abel
  map_smul' := by
    intro r x
    apply TensorProduct.ext'
    intro u v
    rw [LinearMap.smul_apply,both_pair,both_pair,map_smul,← smul_sub,map_smul,map_smul,
      smul_mul_assoc,smul_mul_assoc,← TensorProduct.smul_tmul',TensorProduct.tmul_smul,
      smul_add,RingHom.id_apply]

lemma both_sq (x : L) (z : Double L) : both S x (both S x z) = 0 := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,add_zero]
  | tmul u v =>
    rw [both_pair,map_add,both_pair,both_pair,repeat_zero,repeat_zero,
      TensorProduct.zero_tmul,TensorProduct.tmul_zero,zero_add,add_zero,
      map_mul σ,σ_ι,neg_mul,TensorProduct.neg_tmul,neg_add_cancel]

def decompose : E L →ₗ[ℚ] Double L :=
  CliffordAlgebra.foldr 0 (bothStep S) (by
    intro x z
    change both S x (both S x z) = _
    rw [both_sq]
    simp) ((1 : E L) ⊗ₜ[ℚ] (1 : E L))

lemma decompose_cons (x : L) (u : E L) :
    decompose S (ι ℚ x * u) = both S x (decompose S u) := by
  unfold decompose
  rw [CliffordAlgebra.foldr_mul,CliffordAlgebra.foldr_ι]
  rfl

lemma decompose_scalar (r : ℚ) :
    decompose S (algebraMap ℚ _ r) = r • ((1 : E L) ⊗ₜ[ℚ] (1 : E L)) := by
  unfold decompose
  rw [CliffordAlgebra.foldr_algebraMap]

lemma decompose_B (hw : w ∈ W B p) : decompose S w = (1 : E L) ⊗ₜ[ℚ] w := by
  induction hw using W_induction with
  | scalar r =>
    rw [decompose_scalar,Algebra.algebraMap_eq_smul_one,TensorProduct.tmul_smul]
  | add _ _ _ _ _ ha hb => rw [map_add,ha,hb,TensorProduct.tmul_add]
  | cons _ x _ hx _ ih =>
    rw [decompose_cons,ih,both_pair,S.onB x hx,sub_self,map_zero,zero_mul,
      TensorProduct.zero_tmul,zero_add,map_one]

lemma decompose_pair {u v : E L} (hu : u ∈ W P i) (hv : v ∈ W B p) :
    decompose S (u*v) = u ⊗ₜ[ℚ] v := by
  induction hu using W_induction with
  | scalar r =>
    rw [← Algebra.smul_def,map_smul,decompose_B S hv,Algebra.algebraMap_eq_smul_one,
      TensorProduct.smul_tmul']
  | add _ _ _ _ _ h1 h2 => rw [add_mul,map_add,h1,h2,TensorProduct.add_tmul]
  | cons _ x _ hx _ ih =>
    rw [mul_assoc,decompose_cons,ih,both_pair,S.onP x hx,sub_zero,map_zero,zero_mul,
      TensorProduct.tmul_zero,add_zero]

def includeCell (p : ℕ) : E L →ₗ[ℚ] Chains L :=
  TensorProduct.map LinearMap.id (sectionAt p) ∘ₗ decompose S

def joinCell : Chains L →ₗ[ℚ] E L :=
  TensorProduct.lift (LinearMap.mk₂ ℚ (fun u v => u * project v)
    (by intros; rw [add_mul]) (by intros; simp)
    (by intros; rw [map_add,mul_add]) (by intros; simp))

lemma include_pair {u v : E L} (hu : u ∈ W P i) (hv : v ∈ W B p) :
    includeCell S p (u*v) = u ⊗ₜ[ℚ] (sectionAt p v) := by
  rw [includeCell,LinearMap.comp_apply,decompose_pair S hu hv,TensorProduct.map_tmul]; rfl

lemma join_pair (u : E L) (v : T L) : joinCell (u ⊗ₜ[ℚ] v) = u * project v := by
  rw [joinCell,TensorProduct.lift.tmul]; rfl

lemma include_mem (hw : w ∈ bi P B i p) : includeCell S p w ∈ cell P B i p := by
  refine Submodule.mul_induction_on hw ?_ ?_
  · intro u hu v hv; rw [include_pair S hu hv]; exact in_cell hu (section_mem hv)
  · intro _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb

lemma join_mem {z : Chains L} (hz : z ∈ cell P B i p) : joinCell z ∈ bi P B i p := by
  refine cell_map joinCell hz ?_
  intro u hu v hv; rw [join_pair]; exact Submodule.mul_mem_mul hu (project_mem hv)

lemma join_include (hw : w ∈ bi P B i p) : joinCell (includeCell S p w) = w := by
  refine Submodule.mul_induction_on hw ?_ ?_
  · intro u hu v hv; rw [include_pair S hu hv,join_pair,project_section hv]
  · intro _ _ ha hb; rw [map_add,map_add,ha,hb]

end
end HaefligerThurston.WeightedCE.Tensor
