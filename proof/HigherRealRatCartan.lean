import HigherRealRatDifferential

/-! The Cartan identity, square-zero property, and pullback of
coefficient-valued cochains. -/

noncomputable section
namespace HaefligerThurston.RationalCE
open WeightedCE ExteriorAlgebra

variable {L M A B : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B]
  {r : L →ₗ[ℚ] A →ₗ[ℚ] A} {s : M →ₗ[ℚ] B →ₗ[ℚ] B}

lemma adj_D (h : Acts r) (x : L) (f : Form L A) (z : E L) :
    adj r x (D r f) z = D r (adj r x f) z := by
  induction z using CliffordAlgebra.left_induction generalizing f with
  | algebraMap c => rw [adj_apply,WeightedCE.act_scalar,D_scalar,D_scalar,map_zero,map_zero,sub_zero]
  | add a b i j => rw [map_add,map_add,i,j]
  | ι_mul z y ih =>
    have e := adj_insert r x y (D r f)
    rw [D_insert, D_insert, map_sub, adj_adj r h] at e
    have he := congrArg (fun g : Form L A => g z) e
    simp only [LinearMap.sub_apply,LinearMap.add_apply,ih,iop_apply] at he
    rw [D_cons]
    rw [adj_insert, map_add,LinearMap.add_apply] at he
    rw [eq_sub_of_add_eq' he.symm]
    abel

lemma D_sq (h : Acts r) (f : Form L A) : D r (D r f) = 0 := by
  apply LinearMap.ext
  intro z
  induction z using CliffordAlgebra.left_induction generalizing f with
  | algebraMap c => rw [D_scalar];rfl
  | add a b i j => rw [map_add,map_add,i,j]
  | ι_mul z x ih =>
    rw [D_cons,D_insert,map_sub,LinearMap.sub_apply,adj_D h,ih,
      LinearMap.zero_apply,sub_zero,sub_self,LinearMap.zero_apply]

def outer (u : L →ₗ[ℚ] M) : E L →ₗ[ℚ] E M := (ExteriorAlgebra.map u).toLinearMap

lemma outer_scalar (u : L →ₗ[ℚ] M) (c : ℚ) :
    outer u (algebraMap ℚ _ c) = algebraMap ℚ _ c := (ExteriorAlgebra.map u).commutes c

lemma outer_one (u : L →ₗ[ℚ] M) : outer u 1 = 1 := map_one (ExteriorAlgebra.map u)

lemma outer_cons (u : L →ₗ[ℚ] M) (x : L) (z : E L) :
    outer u (ι ℚ x * z) = ι ℚ (u x) * outer u z := by
  unfold outer;rw [AlgHom.toLinearMap_apply,map_mul,map_apply_ι];rfl

lemma outer_act (u : L →ₗ⁅ℚ⁆ M) (x : L) (z : E L) :
    outer u.toLinearMap (WeightedCE.act x z) = WeightedCE.act (u x) (outer u.toLinearMap z) := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap c => rw [WeightedCE.act_scalar,map_zero,outer_scalar,WeightedCE.act_scalar]
  | add a b i j => simp only [map_add,i,j]
  | ι_mul z y ih =>
    rw [WeightedCE.act_cons,map_add,outer_cons,outer_cons,ih,outer_cons,WeightedCE.act_cons]
    change ι ℚ (u ⁅x,y⁆) * _ + _ = _
    rw [u.map_lie];rfl

def carry (u : L →ₗ[ℚ] M) (v : B →ₗ[ℚ] A) : Form M B →ₗ[ℚ] Form L A where
  toFun f := v.comp (f.comp (outer u))
  map_add' f g := LinearMap.ext fun z => map_add v (f (outer u z)) (g (outer u z))
  map_smul' a f := LinearMap.ext fun z => map_smul v a (f (outer u z))

lemma carry_apply (u : L →ₗ[ℚ] M) (v : B →ₗ[ℚ] A) (f : Form M B) (z : E L) :
    carry u v f z = v (f (outer u z)) := rfl

lemma iop_carry (u : L →ₗ[ℚ] M) (v : B →ₗ[ℚ] A) (f : Form M B) (x : L) :
    iop x (carry u v f) = carry u v (iop (u x) f) := by
  apply LinearMap.ext
  intro z
  rw [iop_apply,carry_apply,outer_cons,carry_apply,iop_apply]

lemma D_carry (u : L →ₗ⁅ℚ⁆ M) (v : B →ₗ[ℚ] A)
    (hv : ∀ x b, r x (v b) = v (s (u x) b)) (f : Form M B) :
    D r (carry u.toLinearMap v f) = carry u.toLinearMap v (D s f) := by
  apply LinearMap.ext
  intro z
  induction z using CliffordAlgebra.left_induction generalizing f with
  | algebraMap c => rw [D_scalar,carry_apply,outer_scalar,D_scalar,map_zero]
  | add a b i j => rw [map_add,map_add,i,j]
  | ι_mul z x ih =>
    rw [D_cons,adj_apply,iop_carry,ih,carry_apply,carry_apply,carry_apply,carry_apply,
      outer_cons,D_cons,adj_apply,outer_act,hv,map_sub,map_sub]
    rfl

lemma D_coeff (v : A →ₗ[ℚ] A) (hv : ∀ x b, r x (v b) = v (r x b)) (f : Form L A) :
    D r (v.comp f) = v.comp (D r f) := by
  apply LinearMap.ext
  intro z
  induction z using CliffordAlgebra.left_induction generalizing f with
  | algebraMap c => rw [D_scalar,LinearMap.comp_apply,D_scalar,map_zero]
  | add a b i j => rw [map_add,map_add,i,j]
  | ι_mul z x ih =>
    rw [D_cons,adj_apply,show iop x (v.comp f) = v.comp (iop x f) from rfl,
      ih,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply,
      D_cons,adj_apply,hv,map_sub,map_sub]

end HaefligerThurston.RationalCE
