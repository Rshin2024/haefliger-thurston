import WeightedCEDecompose

/-!
# Chain maps from and to the ordinary tensor row

Both maps and their retraction are proved on the homogeneous row.
The only remaining comparison input is then the ordinary specialization
over the operator ring, before taking any exterior quotient of the
supported slots.
-/

namespace HaefligerThurston.WeightedCE.Tensor
noncomputable section
open ExteriorAlgebra
open scoped TensorProduct

variable {L : Type} [LieRing L] [LieAlgebra ℚ L]
  {P B : Submodule ℚ L} {i p : ℕ} {w : E L} {z : Chains L} {x : L}

lemma join_front (x : L) (z : Chains L) : joinCell (front x z) = ι ℚ x * joinCell z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,map_add,mul_add]
  | tmul u v => rw [front_tmul,join_pair,join_pair,mul_assoc]

lemma join_diag (x : L) (z : Chains L) : joinCell (diag x z) = act x (joinCell z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | tmul u v => rw [diag_tmul,map_add,join_pair,join_pair,join_pair,project_action,act_mul]

variable (S : Semidirect P B)

theorem join_chain (hz : z ∈ cell P B i p) : S.hor (joinCell z) = joinCell (boundary z) := by
  refine cell_eq (S.hor ∘ₗ joinCell) (joinCell ∘ₗ boundary) hz ?_
  intro u hu v hv
  clear hz
  change S.hor (joinCell _) = joinCell (boundary _)
  induction hu using W_induction with
  | scalar r =>
    rw [boundary_scalar,map_zero,join_pair,← Algebra.smul_def,map_smul,
      S.hor_B (project_mem hv),smul_zero]
  | add _ _ _ _ _ h1 h2 => simp only [TensorProduct.add_tmul,map_add,h1,h2]
  | cons _ y _ hy _ ih =>
    rw [← front_tmul,join_front,S.hor_cons hy,ih,boundary_front,map_sub,join_diag,join_front]

lemma include_front (hx : x ∈ P) (p : ℕ) (w : E L) :
    includeCell S p (ι ℚ x * w) = front x (includeCell S p w) := by
  rw [includeCell,LinearMap.comp_apply,decompose_cons,LinearMap.comp_apply]
  generalize decompose S w = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ ha hb => simp only [map_add,ha,hb]
  | tmul u v =>
    rw [both_pair,S.onP x hx,sub_zero,map_zero,zero_mul,TensorProduct.tmul_zero,add_zero,
      TensorProduct.map_tmul,TensorProduct.map_tmul,front_tmul]
    rfl

lemma include_act (hx : x ∈ P) (hw : w ∈ bi P B i p) :
    includeCell S p (act x w) = diag x (includeCell S p w) := by
  refine Submodule.mul_induction_on hw ?_ ?_
  · intro u hu v hv
    rw [act_mul,map_add,include_pair S (S.act_P hx hu) hv,
      include_pair S hu (act_mem S.ideal x hv),include_pair S hu hv,diag_tmul,section_action]
  · intro _ _ ha hb; rw [map_add,map_add,ha,hb,map_add,map_add]

theorem include_chain (hw : w ∈ bi P B i p) :
    includeCell S p (S.hor w) = boundary (includeCell S p w) := by
  refine Submodule.mul_induction_on hw ?_ ?_
  · intro u hu v hv
    clear hw
    induction hu using W_induction with
    | scalar r =>
      rw [include_pair S (scalar_mem r) hv,boundary_scalar,← Algebra.smul_def,
        map_smul,S.hor_B hv,smul_zero,map_zero]
    | add _ _ _ _ _ h1 h2 => simp only [add_mul,map_add,h1,h2]
    | cons i y u hy hu ih =>
      have m : u*v ∈ bi P B i p := Submodule.mul_mem_mul hu hv
      rw [mul_assoc,S.hor_cons hy,map_sub,include_act S hy m,include_front S hy,ih,
          include_front S hy,boundary_front]
  · intro _ _ ha hb; rw [map_add,map_add,ha,hb,map_add,map_add]

variable {R A T' ι : Type} [Ring R] [AddCommGroup A] [Module R A] [Module ℚ A]
  [AddCommGroup T'] [Module Rᵐᵒᵖ T'] [Module ℚ T']

structure Specialization (P B : Submodule ℚ L) (C : Row R A ι) (T' : Type)
    [AddCommGroup T'] [Module Rᵐᵒᵖ T'] [Module ℚ T'] (p : ℕ) where
  lift : Chains L →ₗ[ℚ] Bal R A T'
  lower : Bal R A T' →ₗ[ℚ] Chains L
  lift_mem : ∀ i, ∀ x ∈ cell P B i p, lift x ∈ C.layer T' i
  lower_mem : ∀ i, ∀ x ∈ C.layer T' i, lower x ∈ cell P B i p
  lift_chain : ∀ i, ∀ x ∈ cell P B i p, lift (boundary x) = Bal.extend T' C.D (lift x)
  lower_chain : ∀ i, ∀ x ∈ C.layer T' i, boundary (lower x) = lower (Bal.extend T' C.D x)
  retract : ∀ i, ∀ x ∈ cell P B i p, lower (lift x) = x

variable {C : Row R A ι}

def realize (M : Specialization P B C T' p) : Realization S C T' p where
  lift := M.lift ∘ₗ includeCell S p
  lower := joinCell ∘ₗ M.lower
  lift_mem i _ hw := M.lift_mem i _ (include_mem S hw)
  lower_mem i _ hz := join_mem (M.lower_mem i _ hz)
  lift_chain i x hw := by
    rw [LinearMap.comp_apply,include_chain S hw,M.lift_chain i _ (include_mem S hw)]
    rfl
  lower_chain i x hz := by
    rw [LinearMap.comp_apply,join_chain S (M.lower_mem i x hz),M.lower_chain i x hz]
    rfl
  retract i x hw := by
    rw [LinearMap.comp_apply,LinearMap.comp_apply,M.retract i _ (include_mem S hw),join_include S hw]

theorem horizontal_of_specialization (M : Specialization P B C T' p) {n : ℕ}
    (h : C.Exact (n+1-p)) : ∃ H, HorizontalAt S p n H :=
  (Realized.mk C (realize S M) h).homotopy

end
end HaefligerThurston.WeightedCE.Tensor
