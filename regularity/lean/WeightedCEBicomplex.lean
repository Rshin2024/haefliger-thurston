import WeightedCESeparation
import Mathlib.Tactic.NormNum

/-!
# The semidirect-product bicomplex, with signs

P is a subalgebra, B an ideal. The linear projection onto B gives the
reflection s, identity on P and minus identity on B. Conjugating the
actual CE differential by its exterior map fixes the horizontal part
and negates the vertical part. The formulas below prove this assertion
without a choice of bases or a tensor-product decomposition theorem.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open ExteriorAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℚ L]
variable {P B : Submodule ℚ L} {i p : ℕ} {u v z : E L} {x : L}

structure Semidirect (P B : Submodule ℚ L) where
  proj : L →ₗ[ℚ] L
  land : ∀ x, proj x ∈ B
  rest : ∀ x, x - proj x ∈ P
  onB : ∀ x ∈ B, proj x = x
  onP : ∀ x ∈ P, proj x = 0
  closed : ∀ x ∈ P, ∀ y ∈ P, ⁅x,y⁆ ∈ P
  ideal : Stable B

def bi (P B : Submodule ℚ L) (i p : ℕ) := W P i * W B p

@[simp] lemma bi_zero : bi P B 0 p = W B p := by simp [bi]

lemma bi_cons (hx : x ∈ P) (hz : z ∈ bi P B i p) : ι ℚ x * z ∈ bi P B (i+1) p := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro a ha b hb; rw [← mul_assoc]; exact Submodule.mul_mem_mul (cons_mem hx ha) hb
  · intro _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb

lemma bi_marked (hz : z ∈ bi P B i (p+1)) : z ∈ marked B (i+p) := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro a ha b hb
    have m : b ∈ marked B p := by
      refine W_succ_induction hb ?_ ?_
      · intro _ hx _ hw; exact mark_mem hx (W_mono le_top hw)
      · intro _ _ h1 h2; exact Submodule.add_mem _ h1 h2
    clear hz
    induction ha using W_induction with
    | scalar r =>
      rw [← Algebra.smul_def,Nat.zero_add]
      exact Submodule.smul_mem _ _ m
    | add _ _ _ _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
    | cons i x _ _ _ ih =>
      rw [mul_assoc,show i+1+p=i+p+1 by omega]
      exact prefix_mark x ih
  · intro _ _ h1 h2; exact Submodule.add_mem _ h1 h2

lemma bi_degree (hz : z ∈ bi P B i p) : z ∈ W ⊤ (i+p) := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro a ha b hb; exact join_mem (W_mono le_top ha) (W_mono le_top hb)
  · intro _ _ h1 h2; exact Submodule.add_mem _ h1 h2

lemma σ_sq (z : E L) : σ (σ z) = z := CliffordAlgebra.involute_involutive z

lemma σ_act (x : L) (z : E L) : σ (act x z) = act x (σ z) := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add _ _ h1 h2 => rw [map_add,map_add,h1,h2,map_add,map_add]
  | ι_mul z y ih =>
    rw [act_cons,map_add,map_mul,map_mul,σ_ι,σ_ι,ih,map_mul,σ_ι,neg_mul,neg_mul,
      neg_mul,map_neg,act_cons,neg_add]

lemma σ_d (z : E L) : σ (d z) = -d (σ z) := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add _ _ h1 h2 => rw [map_add,map_add,h1,h2,map_add,map_add,neg_add]
  | ι_mul z y ih =>
    rw [d_cons,map_sub,σ_act,map_mul,σ_ι,ih,neg_mul_neg,map_mul,σ_ι,neg_mul,map_neg,neg_neg,d_cons]

namespace Semidirect

variable (S : Semidirect P B)

def s : L →ₗ[ℚ] L := LinearMap.id - S.proj - S.proj
def reflect := ExteriorAlgebra.map S.s

lemma s_P (hx : x ∈ P) : S.s x = x := by
  change x - S.proj x - S.proj x = x
  rw [S.onP x hx,sub_zero,sub_zero]

lemma s_B (hx : x ∈ B) : S.s x = -x := by
  change x - S.proj x - S.proj x = -x
  rw [S.onB x hx,sub_self,zero_sub]

lemma reflect_sq (z : E L) : S.reflect (S.reflect z) = z := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add _ _ h1 h2 => rw [map_add,map_add,h1,h2]
  | ι_mul z x ih =>
    have e : S.s (S.s x) = x := by
      change S.s ((x-S.proj x)-S.proj x) = x
      rw [map_sub,S.s_P (S.rest x),S.s_B (S.land x),sub_neg_eq_add,sub_add_cancel]
    unfold reflect at *
    rw [map_mul,map_mul,map_apply_ι,map_apply_ι,e,ih]

lemma reflect_B (hv : v ∈ W B p) : S.reflect v = σ v := by
  induction hv using W_induction with
  | scalar r => rw [AlgHom.commutes,AlgHom.commutes]
  | add _ _ _ _ _ h1 h2 => rw [map_add,map_add,h1,h2]
  | cons _ x _ hx _ ih =>
    unfold reflect at *
    rw [map_mul,map_mul,map_apply_ι,S.s_B hx,map_neg,σ_ι,ih]

lemma reflect_act (hx : x ∈ P) (z : E L) : S.reflect (act x z) = act x (S.reflect z) := by
  have h : ∀ y, err S.s x y = 0 := by
    intro y
    have ey : y = (y-S.proj y)+S.proj y := (sub_add_cancel _ _).symm
    unfold err
    rw [S.s_P hx]
    rw [ey]
    rw [map_add,S.s_P (S.rest y),S.s_B (S.land y),lie_add,lie_neg,lie_add,map_add,
      S.s_P (S.closed x hx _ (S.rest y)),S.s_B (S.ideal x _ (S.land y)),sub_self]
  have e := sub_eq_zero.mp (actErr_zero S.s x h z)
  rw [S.s_P hx] at e
  exact e.symm

def hor : E L →ₗ[ℚ] E L :=
  (2 : ℚ)⁻¹ • (d + S.reflect.toLinearMap ∘ₗ d ∘ₗ S.reflect.toLinearMap)

def ver : E L →ₗ[ℚ] E L := d - S.hor

lemma hor_apply (z : E L) :
    S.hor z = (2 : ℚ)⁻¹ • (d z + S.reflect (d (S.reflect z))) := rfl

lemma hor_B (hv : v ∈ W B p) : S.hor v = 0 := by
  have e : S.reflect (d v) = σ (d v) := by
    cases p with
    | zero => rw [d_zero_mem hv,map_zero,map_zero]
    | succ p => exact S.reflect_B (d_mem S.ideal hv)
  have a : d (S.reflect v) = -S.reflect (d v) := by rw [S.reflect_B hv,e,σ_d,neg_neg]
  rw [S.hor_apply,a,map_neg,S.reflect_sq,add_neg_cancel,smul_zero]

lemma hor_cons (hx : x ∈ P) (z : E L) :
    S.hor (ι ℚ x * z) = act x z - ι ℚ x * S.hor z := by
  have e : S.reflect (ι ℚ x) = ι ℚ x := by unfold reflect; rw [map_apply_ι,S.s_P hx]
  rw [S.hor_apply,d_cons,map_mul,e,d_cons,map_sub,S.reflect_act hx,S.reflect_sq,map_mul,e,
    sub_add_sub_comm,← mul_add,smul_sub,← two_smul ℚ,inv_smul_smul₀ (by norm_num),
    ← mul_smul_comm,← S.hor_apply]

lemma ver_mul (hu : u ∈ W P i) (hv : v ∈ W B p) :
    S.ver (u*v) = σ u * d v := by
  induction hu using W_induction with
  | scalar r =>
    rw [← Algebra.smul_def,map_smul,AlgHom.commutes,← Algebra.smul_def,ver,LinearMap.sub_apply,
      S.hor_B hv,sub_zero]
  | add _ _ _ _ _ h1 h2 => rw [add_mul,map_add,h1,h2,map_add,add_mul]
  | cons _ x u hx _ ih =>
    have e : S.ver (ι ℚ x * (u*v)) = -ι ℚ x * S.ver (u*v) := by
      simp only [ver,LinearMap.sub_apply,d_cons,S.hor_cons hx,neg_mul,mul_sub]
      abel
    rw [mul_assoc,e,ih,map_mul σ,σ_ι,mul_assoc]

lemma ver_bottom (hz : z ∈ bi P B i 1) : S.ver z = 0 := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro u hu v hv; rw [S.ver_mul hu hv,d_one_mem hv,mul_zero]
  · intro _ _ ha hb; rw [map_add,ha,hb,add_zero]

lemma ver_mem (hz : z ∈ bi P B i (p+1)) : S.ver z ∈ bi P B i p := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro u hu v hv
    rw [S.ver_mul hu hv]
    exact Submodule.mul_mem_mul (σ_mem hu) (d_mem S.ideal hv)
  · intro _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb

include S in
lemma act_P (hx : x ∈ P) (hu : u ∈ W P i) : act x u ∈ W P i := by
  induction hu using W_induction with
  | scalar r => rw [act_scalar]; exact Submodule.zero_mem _
  | add _ _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | cons _ y _ hy hu ih =>
    rw [act_cons]
    exact Submodule.add_mem _ (cons_mem (S.closed x hx y hy) hu) (cons_mem hy ih)

include S in
lemma act_bi (hx : x ∈ P) (hz : z ∈ bi P B i p) : act x z ∈ bi P B i p := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro u hu v hv
    rw [act_mul]
    exact Submodule.add_mem _ (Submodule.mul_mem_mul (S.act_P hx hu) hv)
      (Submodule.mul_mem_mul hu (act_mem S.ideal x hv))
  · intro _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb

lemma hor_mem (hz : z ∈ bi P B (i+1) p) : S.hor z ∈ bi P B i p := by
  induction i generalizing z with
  | zero =>
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro u hu v hv
      rw [W_one] at hu
      obtain ⟨x,hx,rfl⟩ := hu
      rw [S.hor_cons hx,S.hor_B hv,mul_zero,sub_zero,bi_zero]
      exact act_mem S.ideal x hv
    · intro _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  | succ i ih =>
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro u hu v hv
      refine W_succ_induction hu ?_ ?_
      · intro x hx w hw
        have a : w*v ∈ bi P B (i+1) p := Submodule.mul_mem_mul hw hv
        rw [mul_assoc,S.hor_cons hx]
        exact Submodule.sub_mem _ (S.act_bi hx a) (bi_cons hx (ih a))
      · intro _ _ ha hb; rw [add_mul,map_add]; exact Submodule.add_mem _ ha hb
    · intro _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb

end Semidirect
end
end HaefligerThurston.WeightedCE
