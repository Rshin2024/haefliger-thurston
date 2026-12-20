import HigherRealRatQuotient

/-! Descent of horizontal closed forms along a central line. -/

noncomputable section
namespace HaefligerThurston.RationalCE
open WeightedCE ExteriorAlgebra Hopf

variable {L M A : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [AddCommGroup A] [Module ℚ A] {ts : Terms}

lemma annihilates {x : L} {f : Form L A} (h : iop x f = 0) (y : L) :
    iop x (iop y f) = 0 := by
  apply LinearMap.ext
  intro z
  have he : f (ι ℚ x * (ι ℚ y * z)) = 0 := DFunLike.congr_fun h _
  have hw := congrArg f (WeightedCE.swap x y z)
  rw [map_add,he,zero_add,map_zero] at hw
  exact hw

namespace Fiber
variable (F : Fiber L M)

lemma p_s (z : E M) : outer F.p.toLinearMap (outer F.s z) = z := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap c => rw [outer_scalar,outer_scalar]
  | add a b i j => rw [map_add,map_add,i,j]
  | ι_mul z y ih =>
    rw [outer_cons,outer_cons,ih,show F.p.toLinearMap (F.s y) = y from F.ps y]

lemma s_p (f : Form L A) (hf : iop F.x f = 0) (z : E L) :
    f (outer F.s (outer F.p.toLinearMap z)) = f z := by
  induction z using CliffordAlgebra.left_induction generalizing f with
  | algebraMap c => rw [outer_scalar,outer_scalar]
  | add a b i j => rw [map_add,map_add,map_add,map_add,i f hf,j f hf]
  | ι_mul z y ih =>
    obtain ⟨t,ht⟩ := F.diff y
    have he : F.s (F.p.toLinearMap y) = y+t • F.x := ht
    rw [outer_cons,outer_cons,he,map_add,map_smul,add_mul,map_add,smul_mul_assoc,map_smul]
    have hz (w : E L) : f (ι ℚ F.x * w) = 0 := DFunLike.congr_fun hf w
    rw [hz,smul_zero,add_zero]
    exact ih (iop y f) (annihilates hf _)

lemma central_act (z : E L) : WeightedCE.act F.x z = 0 := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap c => exact WeightedCE.act_scalar _ _
  | add a b i j => rw [map_add,i,j,add_zero]
  | ι_mul z y ih =>
    rw [WeightedCE.act_cons,← lie_skew,F.central,neg_zero,map_zero,zero_mul,ih,mul_zero,add_zero]

def up := carry F.p.toLinearMap (change (IsMap.lin F.p.toLinearMap))
def down := carry F.s (change (IsMap.lin F.s))

lemma up_apply (f : Form M (P M)) (z : E L) (y : L) :
    (F.up f z).val y = (f (outer F.p.toLinearMap z)).val (F.p y) := rfl

lemma down_apply (f : Form L (P L)) (z : E M) (y : M) :
    (F.down f z).val y = (f (outer F.s z)).val (F.s y) := rfl

lemma down_up (f : Form M (P M)) : F.down (F.up f) = f := by
  apply LinearMap.ext
  intro z; ext y
  rw [down_apply,up_apply,F.p_s,F.ps]

lemma up_injective : Function.Injective F.up := Function.LeftInverse.injective F.down_up

variable [FiniteDimensional ℚ L] [FiniteDimensional ℚ M]

lemma D_up (ts : Terms) (f : Form M (P M)) : D (ρ ts) (F.up f) = F.up (D (ρ ts) f) :=
  D_carry _ _ (ρ_map ts F.p) f

omit [FiniteDimensional ℚ M] in
lemma adj_central (f : Form L (P L)) (z : E L) (ts : Terms) :
    adj (ρ ts) F.x f z = ρ ts F.x (f z) := by
  rw [adj_apply,F.central_act,map_zero,sub_zero]

omit [FiniteDimensional ℚ M] in
lemma up_down (f : Form L (P L)) (hf : iop F.x f = 0) (hc : D (ρ ts) f = 0) :
    F.up (F.down f) = f := by
  have he := D_insert (ρ ts) f F.x
  simp only [hc,hf,map_zero] at he
  have hρ (z : E L) : ρ ts F.x (f z) = 0 := by
    have ht := DFunLike.congr_fun he.symm z
    rwa [LinearMap.sub_apply,LinearMap.zero_apply,sub_zero, F.adj_central] at ht
  apply LinearMap.ext
  intro z; ext y
  obtain ⟨t,ht⟩ := F.diff y
  rw [up_apply,down_apply,F.s_p _ hf,ht,central_kernel F.central _ (hρ z)]

lemma D_down (f : Form L (P L)) (hf : iop F.x f = 0) (hc : D (ρ ts) f = 0) :
    D (ρ ts) (F.down f) = 0 := by
  apply F.up_injective
  rw [← F.D_up,F.up_down _ hf hc,hc,map_zero]

end Fiber
end HaefligerThurston.RationalCE
