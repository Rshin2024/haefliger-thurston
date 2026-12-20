import WeightedCEBicomplex

/-!
# The projection to a fixed number of supported slots

A formal counter is implemented by the shift on ℕ → E L.
The counter step squares to zero, so the projection is alternating.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open ExteriorAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℚ L]
variable {P B : Submodule ℚ L} {i p : ℕ} {u v z : E L} {x : L}

def delay (F : ℕ → E L) : ℕ → E L
  | 0 => 0
  | n+1 => F n

namespace Semidirect
variable (S : Semidirect P B)

def tick : L →ₗ[ℚ] (ℕ → E L) →ₗ[ℚ] (ℕ → E L) :=
  LinearMap.mk₂ ℚ (fun x F n => ι ℚ (x-S.proj x) * F n + ι ℚ (S.proj x) * delay F n)
    (by intro x y F; funext j; rw [map_add,add_sub_add_comm,map_add,map_add,add_mul,add_mul,
         Pi.add_apply]; abel)
    (by intro r x F; funext j; rw [map_smul,← smul_sub,map_smul,map_smul,smul_mul_assoc,
         smul_mul_assoc,← smul_add,Pi.smul_apply])
    (by intro x F G; funext j; cases j <;> simp only [Pi.add_apply,delay,mul_add,mul_zero] <;> abel)
    (by intro r x F; funext j; cases j <;> simp [delay,smul_add])

lemma tick_apply (x : L) (F : ℕ → E L) (j : ℕ) :
    S.tick x F j = ι ℚ (x-S.proj x) * F j + ι ℚ (S.proj x) * delay F j := rfl

lemma tick_sq (x : L) (F : ℕ → E L) : S.tick x (S.tick x F) = 0 := by
  funext j
  cases j with
  | zero => simp only [S.tick_apply,delay,mul_zero,add_zero,repeat_zero,Pi.zero_apply]
  | succ j =>
    rw [S.tick_apply,delay,S.tick_apply,S.tick_apply,delay,mul_add,mul_add,repeat_zero,repeat_zero,
        zero_add,add_zero,swap]
    rfl

def counts : E L →ₗ[ℚ] (ℕ → E L) :=
  CliffordAlgebra.foldr 0 S.tick (by intro x F; rw [S.tick_sq]; simp)
    (fun j => if j = 0 then 1 else 0)

lemma counts_cons (x : L) (z : E L) : S.counts (ι ℚ x * z) = S.tick x (S.counts z) := by
  unfold counts; rw [CliffordAlgebra.foldr_mul,CliffordAlgebra.foldr_ι]

lemma counts_B (hv : v ∈ W B p) (j : ℕ) :
    S.counts v j = if j = p then v else 0 := by
  induction hv using W_induction generalizing j with
  | scalar r =>
    unfold counts
    rw [CliffordAlgebra.foldr_algebraMap,Pi.smul_apply,Algebra.algebraMap_eq_smul_one]
    split <;> simp
  | add _ _ _ _ _ ha hb => rw [map_add,Pi.add_apply,ha,hb]; split <;> simp
  | cons p x _ hx _ ih =>
    rw [S.counts_cons,S.tick_apply,S.onB x hx,sub_self,map_zero,zero_mul,zero_add]
    cases j with
    | zero => simp [delay]
    | succ j => rw [delay,ih]; simp [mul_ite]

lemma counts_mul (hu : u ∈ W P i) (hv : v ∈ W B p) (j : ℕ) :
    S.counts (u*v) j = if j = p then u*v else 0 := by
  induction hu using W_induction with
  | scalar r =>
    rw [← Algebra.smul_def,map_smul,Pi.smul_apply,S.counts_B hv]
    split <;> simp
  | add _ _ _ _ _ ha hb => rw [add_mul,map_add,Pi.add_apply,ha,hb]; split <;> simp
  | cons _ x _ hx _ ih =>
    rw [mul_assoc,S.counts_cons,S.tick_apply,S.onP x hx,sub_zero,map_zero,zero_mul,add_zero,ih]
    split <;> simp

def extract (j : ℕ) : E L →ₗ[ℚ] E L where
  toFun z := S.counts z j
  map_add' := by intros; simp
  map_smul' := by intros; simp

lemma extract_bi (hz : z ∈ bi P B i p) (j : ℕ) :
    S.extract j z = if j = p then z else 0 := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro _ hu _ hv; exact S.counts_mul hu hv j
  · intro _ _ ha hb; rw [map_add,ha,hb]; split <;> simp

end Semidirect
end
end HaefligerThurston.WeightedCE
