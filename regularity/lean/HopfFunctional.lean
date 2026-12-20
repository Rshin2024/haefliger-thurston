import HopfOne

/-!
# Abelian-group-valued alternating tests on rational CE chains

An additive pairing need not have its values in a rational vector space.
We first take values in Hom(ℚ,A), with scalar action by precomposition,
and evaluate at 1 only after descending through the exterior algebra.
-/

noncomputable section
namespace HaefligerThurston.Hopf
open WeightedCE ExteriorAlgebra

def Curves (A : Type) [AddCommGroup A] := ℚ →+ A

namespace Curves
variable {A : Type} [AddCommGroup A]

instance : AddCommGroup (Curves A) := inferInstanceAs (AddCommGroup (ℚ →+ A))

def ev (q : ℚ) : Curves A →+ A :=
  AddMonoidHom.mk' (fun p => (show ℚ →+ A from p) q) (fun _ _ => rfl)

@[ext] lemma ext {f g : Curves A} (h : ∀ q, ev q f = ev q g) : f = g :=
  AddMonoidHom.ext h

instance : Module ℚ (Curves A) where
  smul q f := (show ℚ →+ A from f).comp (AddMonoidHom.mulLeft q)
  one_smul f := by
    apply ext
    intro q
    change ev (1*q) f = ev q f
    rw [one_mul]
  mul_smul p r f := by
    apply ext
    intro q
    change ev (p*r*q) f = ev (r*(p*q)) f
    rw [mul_comm p r,mul_assoc]
  smul_zero _ := by apply ext; intro; rfl
  smul_add _ _ _ := by apply ext; intro; rfl
  zero_smul f := by
    apply ext
    intro q
    change (show ℚ →+ A from f) (0*q) = 0
    rw [zero_mul,map_zero]
  add_smul p r f := by
    apply ext
    intro q
    change (show ℚ →+ A from f) ((p+r)*q) =
      (show ℚ →+ A from f) (p*q) + (show ℚ →+ A from f) (r*q)
    rw [add_mul,map_add]

lemma ev_smul (p r : ℚ) (f : Curves A) : ev r (p • f) = ev (p*r) f := rfl

end Curves

structure PairTest (L A : Type) [LieRing L] [LieAlgebra ℚ L] [AddCommGroup A] where
  b : L → L → A
  left : ∀ x y z, b (x+y) z = b x z + b y z
  right : ∀ x y z, b x (y+z) = b x y + b x z
  skew : ∀ x y, b x y = -b y x
  cyclic : ∀ x y z, b ⁅x,y⁆ z + b ⁅z,x⁆ y + b ⁅y,z⁆ x = 0

namespace PairTest
open Curves
variable {L A : Type} [LieRing L] [LieAlgebra ℚ L] [AddCommGroup A]
  (B : PairTest L A)

def family (x y : L) : Curves A :=
  AddMonoidHom.mk' (fun r : ℚ => B.b (r • x) y) (by intro p q; rw [add_smul,B.left])

lemma eval (x y : L) (q : ℚ) : ev q (B.family x y) = B.b (q • x) y := rfl

def row (x : L) : L →ₗ[ℚ] Curves A :=
  (AddMonoidHom.mk' (B.family x) (by
    intro u v
    apply Curves.ext
    intro q
    rw [map_add,B.eval,B.eval,B.eval,B.right])).toRatLinearMap

def form : L →ₗ[ℚ] L →ₗ[ℚ] Curves A :=
  (AddMonoidHom.mk' B.row (by
    intro x y
    apply LinearMap.ext
    intro u
    apply Curves.ext
    intro q
    change ev q (B.family (x+y) u) = ev q (B.family x u + B.family y u)
    rw [map_add,B.eval,B.eval,B.eval,smul_add,B.left])).toRatLinearMap

lemma form_ev (x y : L) (q : ℚ) : ev q (B.form x y) = B.b (q • x) y := rfl

lemma form_one (x y : L) : ev 1 (B.form x y) = B.b x y := by rw [form_ev,one_smul]

lemma alt (x : L) : B.form x x = 0 := by
  have h : B.form x x = -B.form x x := by
    apply Curves.ext
    intro q
    rw [map_neg]
    conv_lhs =>
      rw [B.form_ev, B.skew, ← B.form_one x (q • x),map_smul, ev_smul, mul_one]
  have h₂ : (2:ℚ) • B.form x x = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp h₂).resolve_left (by norm_num)

abbrev State (L A : Type) [AddCommGroup A] := Curves A × L × ℚ

def step : L →ₗ[ℚ] State L A →ₗ[ℚ] State L A :=
  LinearMap.mk₂ ℚ (fun x v => (B.form x v.2.1,v.2.2 • x,0))
    (by intros; simp [smul_add])
    (by intro q x v; simp; exact smul_comm _ _ _)
    (by intros; simp [add_smul])
    (by intros; simp [smul_smul])

lemma step_def (x : L) (v : State L A) :
    B.step x v = (B.form x v.2.1,v.2.2 • x,0) := rfl

def fold : E L →ₗ[ℚ] State L A :=
  CliffordAlgebra.foldr 0 B.step (by intro x v; simp [B.step_def,B.alt]) (0,0,1)

def test : E L →+ A := (ev 1).comp
  (((LinearMap.fst ℚ (Curves A) (L × ℚ)).comp B.fold).toAddMonoidHom)

lemma test_pair (x y : L) : B.test (ι ℚ x * ι ℚ y) = B.b x y := by
  change ev 1 (B.fold (ι ℚ x * ι ℚ y)).1 = _
  unfold fold
  rw [CliffordAlgebra.foldr_mul,CliffordAlgebra.foldr_ι,CliffordAlgebra.foldr_ι,
    B.step_def,B.step_def]
  exact (by simpa only [one_smul] using B.form_one x y)

lemma test_triple (x y z : L) :
    B.test (d (ι ℚ x * (ι ℚ y * ι ℚ z))) = 0 := by
  rw [Grading.d_triple,map_sub,map_add,B.test_pair,B.test_pair,B.test_pair,
    B.skew y, ← lie_skew x z]
  have hn (u v : L) : B.b (-u) v = -B.b u v := by
    rw [← B.form_one, ← B.form_one u v,map_neg,LinearMap.neg_apply,map_neg]
  rw [hn,neg_neg,B.skew x,sub_neg_eq_add,B.cyclic]

theorem boundary {z : E L} (h : z ∈ W ⊤ 3) : B.test (d z) = 0 := by
  refine W_succ_induction h ?_ ?_
  · intro x _ t ht
    refine W_succ_induction ht ?_ ?_
    · intro y _ u hu
      rw [W_one] at hu
      obtain ⟨w,_,rfl⟩ := hu
      exact B.test_triple x y w
    · intro u v hu hv
      rw [mul_add,map_add,map_add,hu,hv,zero_add]
  · intro u v hu hv
    rw [map_add,map_add,hu,hv,zero_add]

end PairTest
end HaefligerThurston.Hopf
