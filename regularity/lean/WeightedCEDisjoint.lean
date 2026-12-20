import WeightedCETransport

/-!
# Exterior chains for commuting ideals

A direct proof of the graded product identity and the spanning result
needed for the disjoint-ball homotopy.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open ExteriorAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℚ L]
variable {I O J B : Submodule ℚ L} {u v z : E L} {p q k n : ℕ} {x : L}

lemma act_far (h : Distant I O) (hx : x ∈ I) (hv : v ∈ W O q) : act x v = 0 := by
  induction hv using W_induction with
  | scalar r => exact act_scalar x r
  | add _ _ _ _ _ ha hb => rw [map_add,ha,hb,add_zero]
  | cons _ y _ hy _ ih =>
    rw [act_cons,h x hx y hy,map_zero,zero_mul,ih,mul_zero,zero_add]

theorem d_far (h : Distant I O) (hu : u ∈ W I p) (hv : v ∈ W O q) :
    d (u*v) = d u * v + σ u * d v := by
  induction hu using W_induction with
  | scalar r =>
    rw [← Algebra.smul_def,map_smul,d_scalar,zero_mul,zero_add,AlgHom.commutes,← Algebra.smul_def]
  | add _ _ _ _ _ ha hb =>
    rw [add_mul,map_add,ha,hb,map_add,map_add,add_mul,add_mul]
    abel
  | cons _ x _ hx _ ih =>
    rw [mul_assoc,d_cons,d_cons,act_mul,act_far h hx hv,mul_zero,add_zero,ih,mul_add,
        map_mul σ,σ_ι,neg_mul,neg_mul,sub_mul,mul_assoc,mul_assoc]
    abel

lemma σ_sign (hu : u ∈ W I p) : σ u = ((-1 : ℚ)^p) • u := by
  induction hu using W_induction with
  | scalar r => rw [AlgHom.commutes,pow_zero,one_smul]
  | add _ _ _ _ _ ha hb => rw [map_add,ha,hb,smul_add]
  | cons _ x _ _ _ ih =>
    rw [map_mul,σ_ι,neg_mul,ih,mul_smul_comm,pow_succ',mul_smul,neg_one_smul]

lemma σ_odd {H : E L →ₗ[ℚ] E L} (hu : u ∈ W I p) (hh : H u ∈ W J (p+1)) :
    H (σ u) = -σ (H u) := by
  rw [σ_sign hu,σ_sign hh,pow_succ',mul_smul,neg_one_smul,neg_neg,map_smul]

def blocks (I O : Submodule ℚ L) (k : ℕ) : Submodule ℚ (E L) :=
  Submodule.span ℚ {z | ∃ p q : ℕ, p+q=k ∧ ∃ u ∈ W I p, ∃ v ∈ W O q, z = u*v}

lemma in_blocks (hu : u ∈ W I p) (hv : v ∈ W O q) : u*v ∈ blocks I O (p+q) :=
  Submodule.subset_span ⟨p,q,rfl,u,hu,v,hv,rfl⟩

lemma block_union (hz : z ∈ W (I ⊔ O) k) : z ∈ blocks I O k := by
  induction hz using W_induction with
  | scalar r =>
    simpa only [mul_one] using in_blocks (scalar_mem (I := I) r) (unit_mem (I := O))
  | add _ _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
  | cons k x w hx _ ih =>
    refine show w ∈ (blocks I O (k+1)).comap (Algebra.lmul ℚ (E L) (ι ℚ x)) from
      Submodule.span_le.mpr ?_ ih
    rintro _ ⟨p,q,rfl,a,ha,b,hb,rfl⟩
    change ι ℚ x * (a*b) ∈ blocks I O (p+q+1)
    obtain ⟨y,hy,o,ho,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add,add_mul,← mul_assoc,← mul_assoc]
    refine Submodule.add_mem _ ?_ ?_
    · rw [show p+q+1=p+1+q by omega]; exact in_blocks (cons_mem hy ha) hb
    · have e : ι ℚ o * a = σ a * ι ℚ o := by rw [move o (σ a),σ_sq]
      rw [e,mul_assoc,show p+q+1=p+(q+1) by omega]
      exact in_blocks (σ_mem ha) (cons_mem ho hb)

lemma blocks_map {R : Submodule ℚ (E L)} (H : E L →ₗ[ℚ] E L)
    (hz : z ∈ W (I ⊔ O) k)
    (h : ∀ p q, p+q=k → ∀ u ∈ W I p, ∀ v ∈ W O q, H (u*v) ∈ R) : H z ∈ R := by
  refine show z ∈ R.comap H from Submodule.span_le.mpr ?_ (block_union hz)
  rintro _ ⟨p,q,e,u,hu,v,hv,rfl⟩
  exact h p q e u hu v hv

variable (θ : L →ₗ[ℚ] L) (H : E L →ₗ[ℚ] E L)

lemma split_outer_word (hO : ∀ x ∈ O, θ x = 0) (hv : v ∈ W O q) (a b : E L) :
    splitRec θ H v a b = H a * (b*v) := by
  induction hv using W_induction generalizing b with
  | scalar r =>
    rw [Algebra.algebraMap_eq_smul_one,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
        splitRec_one,mul_smul_comm,mul_one,mul_smul_comm]
  | add _ _ _ _ _ ha hb =>
    rw [map_add,LinearMap.add_apply,LinearMap.add_apply,ha,hb,mul_add,mul_add]
  | cons _ x _ hx _ ih =>
    rw [splitRec_cons,hO x hx,map_zero,mul_zero,map_zero,LinearMap.zero_apply,zero_add,sub_zero,
      ih,mul_assoc]

lemma split_far (hI : ∀ x ∈ I, θ x = x) (hO : ∀ x ∈ O, θ x = 0)
    (hu : u ∈ W I p) (hv : v ∈ W O q) : splitH θ H (u*v) = H u * v := by
  change splitRec θ H _ 1 1 = _
  rw [splitRec_inner θ H hI hu,one_mul,split_outer_word θ H hO hv,one_mul]

def outerMap : E L →ₗ[ℚ] E L := (ExteriorAlgebra.map (LinearMap.id - θ)).toLinearMap

lemma outerMap_fixed (hO : ∀ x ∈ O, θ x = 0) (hv : v ∈ W O q) : outerMap θ v = v := by
  change ExteriorAlgebra.map (LinearMap.id - θ) v = v
  induction hv using W_induction with
  | scalar r => rw [AlgHom.commutes]
  | add _ _ _ _ _ ha hb => rw [map_add,ha,hb]
  | cons _ x _ hx _ ih =>
    rw [map_mul,map_apply_ι,LinearMap.sub_apply,LinearMap.id_apply,hO x hx,sub_zero,ih]

lemma outerMap_zero (hI : ∀ x ∈ I, θ x = x) (hp : 1 ≤ p) (hu : u ∈ W I p) (v : E L) :
    outerMap θ (u*v) = 0 := by
  cases p with
  | zero => omega
  | succ p =>
    change ExteriorAlgebra.map (LinearMap.id - θ) (u*v) = 0
    rw [map_mul]
    suffices ExteriorAlgebra.map (LinearMap.id - θ) u = 0 by rw [this,zero_mul]
    refine W_succ_induction hu ?_ ?_
    · intro x hx _ _
      rw [map_mul,map_apply_ι,LinearMap.sub_apply,LinearMap.id_apply,hI x hx,sub_self,map_zero,
        zero_mul]
    · intro _ _ ha hb; rw [map_add,ha,hb,add_zero]

end
end HaefligerThurston.WeightedCE
