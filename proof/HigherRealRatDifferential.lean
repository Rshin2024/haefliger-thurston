import HigherRealRatFiber

/-!
# Lie cochains with coefficients on the full exterior algebra

Evaluation is homogeneous degree by degree. Clifford folding ensures
the Cartan recursion respects all alternating relations. With trivial
coefficients the differential is dual to the negative of WeightedCE.d.
-/

noncomputable section
namespace HaefligerThurston.RationalCE
open WeightedCE ExteriorAlgebra

abbrev Form (L A : Type) [LieRing L] [LieAlgebra ℚ L] [AddCommGroup A] [Module ℚ A] :=
  E L →ₗ[ℚ] A

variable {L A : Type} [LieRing L] [LieAlgebra ℚ L] [AddCommGroup A] [Module ℚ A]
  (r : L →ₗ[ℚ] A →ₗ[ℚ] A)

def iop (x : L) : Form L A →ₗ[ℚ] Form L A where
  toFun f := f.comp (Grading.leftMul (ι ℚ x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma iop_apply (x : L) (f : Form L A) (z : E L) :
    iop x f z = f (ι ℚ x * z) := rfl

lemma iop_add (x y : L) (f : Form L A) : iop (x+y) f = iop x f + iop y f := by
  apply LinearMap.ext
  intro z; simp only [iop_apply,map_add,add_mul,LinearMap.add_apply]

lemma iop_smul (a : ℚ) (x : L) (f : Form L A) : iop (a • x) f = a • iop x f := by
  apply LinearMap.ext
  intro z; simp only [iop_apply,map_smul,smul_mul_assoc,LinearMap.smul_apply]

lemma iop_sq (x : L) (f : Form L A) : iop x (iop x f) = 0 := by
  apply LinearMap.ext
  intro z; rw [iop_apply,iop_apply,repeat_zero,map_zero];rfl

def adj (x : L) : Form L A →ₗ[ℚ] Form L A where
  toFun f := (r x).comp f - f.comp (WeightedCE.act x)
  map_add' _ _ := by
    apply LinearMap.ext; intro z
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.add_apply,map_add];abel
  map_smul' _ _ := by
    apply LinearMap.ext; intro z
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,LinearMap.smul_apply,map_smul,
      RingHom.id_apply,smul_sub]

lemma adj_apply (x : L) (f : Form L A) (z : E L) :
    adj r x f z = r x (f z) - f (WeightedCE.act x z) := rfl

lemma adj_add (x y : L) (f : Form L A) : adj r (x+y) f = adj r x f + adj r y f := by
  apply LinearMap.ext
  intro z
  simp only [adj_apply,act_add,map_add,LinearMap.add_apply]
  abel

lemma adj_smul (a : ℚ) (x : L) (f : Form L A) : adj r (a • x) f = a • adj r x f := by
  apply LinearMap.ext
  intro z
  simp only [adj_apply,act_smul,map_smul,LinearMap.smul_apply,smul_sub]

lemma adj_insert (x y : L) (f : Form L A) :
    adj r x (iop y f) = iop ⁅x,y⁆ f + iop y (adj r x f) := by
  apply LinearMap.ext
  intro z
  simp only [adj_apply,iop_apply,act_cons,LinearMap.add_apply,map_add]
  abel

lemma adj_adj (h : Acts r) (x y : L) (f : Form L A) :
    adj r x (adj r y f) = adj r ⁅x,y⁆ f + adj r y (adj r x f) := by
  apply LinearMap.ext
  intro z
  simp only [adj_apply,map_sub,LinearMap.add_apply]
  rw [act_comm x y,map_add,← h x y]
  abel

abbrev Eval (L A : Type) [LieRing L] [LieAlgebra ℚ L] [AddCommGroup A] [Module ℚ A] :=
  Form L A →ₗ[ℚ] A

lemma at_eval (z : E L) (f : Form L A) : LinearMap.applyₗ z f = f z := rfl

def step : L →ₗ[ℚ] (E L × Eval L A) →ₗ[ℚ] Eval L A where
  toFun x :=
    { toFun := fun w => (LinearMap.applyₗ (M:=E L) (M₂:=A) (R:=ℚ) w.1).comp (adj r x) -
        w.2.comp (iop x)
      map_add' := by
        intros;apply LinearMap.ext; intro f
        simp only [Prod.fst_add,Prod.snd_add,LinearMap.sub_apply,LinearMap.comp_apply,
          at_eval,LinearMap.add_apply,map_add];abel
      map_smul' := by
        intros;apply LinearMap.ext; intro f
        simp only [Prod.smul_fst,Prod.smul_snd,LinearMap.sub_apply,LinearMap.comp_apply,
          at_eval,LinearMap.smul_apply,map_smul,smul_sub,RingHom.id_apply] }
  map_add' := by
    intros; apply LinearMap.ext;intro w;apply LinearMap.ext;intro f
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sub_apply,LinearMap.comp_apply,
      at_eval,LinearMap.add_apply,adj_add,iop_add,map_add];abel
  map_smul' := by
    intros; apply LinearMap.ext;intro w;apply LinearMap.ext;intro f
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.sub_apply,LinearMap.comp_apply,
      at_eval,LinearMap.smul_apply,adj_smul,iop_smul,map_smul,smul_sub,
      RingHom.id_apply]

lemma step_apply (x : L) (z : E L) (w : Eval L A) (f : Form L A) :
    step r x (z,w) f = adj r x f z - w (iop x f) := rfl

def D : Form L A →ₗ[ℚ] Form L A :=
  (CliffordAlgebra.foldr' 0 (step r) (by
    intro x z w
    apply LinearMap.ext
    intro f
    rw [step_apply,step_apply,iop_sq,map_zero,sub_zero,adj_insert,lie_self]
    change adj r x f (ι ℚ x * z) -
      (f (ι ℚ (0:L) * z) + adj r x f (ι ℚ x * z)) = _
    rw [map_zero,zero_mul,map_zero,zero_add,sub_self]
    simp) 0).flip

lemma D_scalar (f : Form L A) (c : ℚ) : D r f (algebraMap ℚ _ c) = 0 := by
  unfold D
  rw [LinearMap.flip_apply,CliffordAlgebra.foldr'_algebraMap,smul_zero];rfl

lemma D_one (f : Form L A) : D r f 1 = 0 := by simpa using D_scalar r f 1

lemma D_cons (f : Form L A) (x : L) (z : E L) :
    D r f (ι ℚ x * z) = adj r x f z - D r (iop x f) z := by
  unfold D
  rw [LinearMap.flip_apply,CliffordAlgebra.foldr'_ι_mul]
  rfl

lemma D_insert (f : Form L A) (x : L) : iop x (D r f) = adj r x f - D r (iop x f) :=
  LinearMap.ext fun z => D_cons r f x z

end HaefligerThurston.RationalCE
