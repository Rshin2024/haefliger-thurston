import WeightedCECutoff

/-!
# Splitting the wedge by a linear cutoff

The accumulator has a left word u and a right word v.  Appending θx on the
left moves it past v, hence the grade involution σ(v).  This construction
requires no basis, complement or canonical decomposition of a supported
field into independent summands.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open ExteriorAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℚ L]
variable {I O : Submodule ℚ L} {p q : ℕ} {u v : E L}

abbrev σ : E L →ₐ[ℚ] E L := CliffordAlgebra.involute

@[simp] lemma σ_ι (x : L) : σ (ι ℚ x) = -ι ℚ x := CliffordAlgebra.involute_ι x

lemma move (x : L) (v : E L) : v * ι ℚ x = ι ℚ x * σ v := by
  induction v using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes,Algebra.commutes]
  | add a b ha hb => rw [add_mul,ha,hb,map_add,mul_add]
  | ι_mul v y ih => rw [mul_assoc,ih,swap_neg,map_mul,σ_ι,neg_mul,mul_neg]

lemma σ_mem (hu : u ∈ W I p) : σ u ∈ W I p := by
  induction hu using W_induction with
  | scalar r => rw [AlgHom.commutes]; exact scalar_mem r
  | add _ _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | cons _ _ _ hx _ ih =>
    rw [map_mul,σ_ι,neg_mul]; exact Submodule.neg_mem _ (cons_mem hx ih)

lemma σ_mark (hv : v ∈ marked O q) : σ v ∈ marked O q := by
  refine mark_induction hv ?_ ?_
  · intro x hx w hw
    rw [map_mul,σ_ι,neg_mul]; exact Submodule.neg_mem _ (mark_mem hx (σ_mem hw))
  · intro _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb

lemma mark_join (hv : v ∈ marked O q) (hu : u ∈ W ⊤ p) : v*u ∈ marked O (q+p) := by
  refine mark_induction hv ?_ ?_
  · intro x hx w hw; rw [mul_assoc]; exact mark_mem hx (join_mem hw hu)
  · intro _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb

abbrev Bil (L : Type) [LieRing L] [LieAlgebra ℚ L] := E L →ₗ[ℚ] E L →ₗ[ℚ] E L

variable (θ : L →ₗ[ℚ] L) (H : E L →ₗ[ℚ] E L)

def advance (x : L) (F : Bil L) : Bil L :=
  LinearMap.mk₂ ℚ (fun u v => F (u * ι ℚ (θ x)) (σ v) + F u (v * ι ℚ (x - θ x)))
    (by intros; simp only [add_mul,map_add,LinearMap.add_apply]; abel)
    (by intros; simp [smul_add])
    (by intros; simp only [add_mul,map_add]; abel)
    (by intros; simp [smul_add])

lemma advance_apply (x : L) (F : Bil L) (u v : E L) :
    advance θ x F u v = F (u * ι ℚ (θ x)) (σ v) + F u (v * ι ℚ (x - θ x)) := rfl

def splitStep : L →ₗ[ℚ] Bil L →ₗ[ℚ] Bil L :=
  LinearMap.mk₂ ℚ (advance θ)
    (by
      intro x y F; ext u v
      rw [advance_apply,map_add,add_sub_add_comm,map_add,map_add,mul_add,mul_add]
      simp only [map_add,LinearMap.add_apply,advance_apply]; abel)
    (by
      intro r x F; ext u v
      rw [advance_apply,map_smul,← smul_sub,map_smul,map_smul,mul_smul_comm,mul_smul_comm]
      simp [advance_apply,smul_add])
    (by intro x F G; ext u v; simp only [advance_apply,LinearMap.add_apply]; abel)
    (by intro x r F; ext u v; simp [advance_apply,smul_add])

lemma splitStep_square (x : L) (F : Bil L) : splitStep θ x (splitStep θ x F) = 0 := by
  change advance θ x (advance θ x F) = 0
  ext u v
  rw [advance_apply,advance_apply,advance_apply,map_mul σ,σ_ι,mul_neg,
      mul_assoc u,ι_sq_zero,mul_zero,map_zero,mul_assoc v,ι_sq_zero,mul_zero]
  simp

def splitRec : E L →ₗ[ℚ] Bil L :=
  CliffordAlgebra.foldr 0 (splitStep θ) (by intro x F; rw [splitStep_square]; simp)
    (LinearMap.mk₂ ℚ (fun u v => H u * v) (by intros; simp [add_mul]) (by intros; simp)
      (by intros; simp [mul_add]) (by intros; simp))

lemma splitRec_one (u v : E L) : splitRec θ H 1 u v = H u * v := by
  unfold splitRec; rw [CliffordAlgebra.foldr_one]; rfl

lemma splitRec_cons (x : L) (w u v : E L) :
    splitRec θ H (ι ℚ x * w) u v = splitRec θ H w (u * ι ℚ (θ x)) (σ v)
      + splitRec θ H w u (v * ι ℚ (x-θ x)) := by
  unfold splitRec
  rw [CliffordAlgebra.foldr_mul,CliffordAlgebra.foldr_ι]
  rfl

lemma splitRec_inner (hθ : ∀ x ∈ I, θ x = x) (hu : u ∈ W I p) (w a : E L) :
    splitRec θ H (u*w) a 1 = splitRec θ H w (a*u) 1 := by
  induction hu using W_induction generalizing a with
  | scalar r =>
    rw [← Algebra.smul_def,← Algebra.commutes,← Algebra.smul_def]
    simp
  | add _ _ _ _ _ ha hb =>
    simp only [add_mul,mul_add,map_add,LinearMap.add_apply,ha,hb]
  | cons _ x _ hx _ ih =>
    rw [mul_assoc,splitRec_cons,hθ x hx,sub_self,map_zero,mul_zero,map_zero,add_zero,map_one,
      ih,mul_assoc]

lemma splitRec_outer (x : L) (hx : θ x = 0) (w a : E L) :
    splitRec θ H (ι ℚ x * w) a 1 = splitRec θ H w a (ι ℚ x) := by
  rw [splitRec_cons,hx,map_zero,mul_zero,map_zero,LinearMap.zero_apply,zero_add,sub_zero,one_mul]

def splitH : E L →ₗ[ℚ] E L where
  toFun w := splitRec θ H w 1 1
  map_add' := by intros; simp
  map_smul' := by intros; simp

lemma splitH_head (hθ : ∀ x ∈ I, θ x = x) (hu : u ∈ W I p) (x : L) (hx : θ x = 0)
    (w : E L) : splitH θ H (u * (ι ℚ x * w)) = splitRec θ H w u (ι ℚ x) := by
  change splitRec θ H _ 1 1 = _
  rw [splitRec_inner θ H hθ hu,one_mul,splitRec_outer θ H x hx]

end
end HaefligerThurston.WeightedCE
