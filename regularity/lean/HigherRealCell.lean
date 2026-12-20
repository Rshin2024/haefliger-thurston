import HigherRealPin
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.NoncommRing

/-!
# Lie derivatives with polynomial coefficients

A cell represents a single evaluation of the fields. Its translation
operators U and matrix units B may act on any coefficient module.
The anchor will use zero translation operators and the trace-shifted
matrix units. The other cells use the left Weyl operations.
-/

noncomputable section
namespace HaefligerThurston.Pinned
open Module Matrix MvPolynomial

variable {R A V : Type} [Fintype R] [DecidableEq R] [CommRing A]
    [AddCommGroup V] [Module A V] {t : A}

def jac (f : Vec R A) : Matrix R R (Scalar R A) :=
  Matrix.of fun a b => pderiv (some b) (f a)

def flowMatrix (f : Vec R A) (M : Matrix R R (Scalar R A)) : Matrix R R (Scalar R A) :=
  Matrix.of fun a b => transport f (M a b)

omit [DecidableEq R] in
lemma partial_transport (f : Vec R A) (p : Scalar R A) (a : R) :
    pderiv (some a) (transport f p) =
      transport f (pderiv (some a) p) +
      ∑ b, pderiv (some b) p * pderiv (some a) (f b) := by
  unfold transport
  rw [map_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [pderiv_mul,partial_comm];ring

omit [DecidableEq R] [Fintype R] [Module A V] in
private lemma jac_reorder (x y z w : V) : x+y-(z+w) = x-z-(w-y) := by abel

omit [DecidableEq R] in
lemma jac_br (f g : Vec R A) :
    jac (br f g) = flowMatrix f (jac g) - flowMatrix g (jac f) -
      (jac f * jac g - jac g * jac f) := by
  ext a b
  simp only [jac,br,flowMatrix,Matrix.of_apply,Matrix.sub_apply,Matrix.mul_apply,map_sub,
    partial_transport]
  exact jac_reorder _ _ _ _

structure Cell (R : Type) [Fintype R] [DecidableEq R] {A : Type} [CommRing A] (t : A)
    (V : Type) [AddCommGroup V] [Module A V] where
  L : Scalar R A →ₐ[A] End A V
  U : R → End A V
  B : R → R → End A V
  UU : ∀ a b, Commute (U a) (U b)
  BU : ∀ i j a, Commute (B i j) (U a)
  BL : ∀ i j p, Commute (B i j) (L p)
  BB : ∀ i j a b, B i j * B a b - B a b * B i j =
    (if j=a then B i b else 0) - (if b=i then B a j else 0)
  TL : ∀ (f : K R t) p, (∑ a, L (f.val a) * U a) * L p -
    L p * (∑ a, L (f.val a) * U a) = L (transport f.val p)

namespace Cell
variable (H : Cell R t V)

def T (f : Vec R A) : End A V := ∑ a, H.L (f a) * H.U a
def J (M : Matrix R R (Scalar R A)) : End A V :=
  ∑ i, ∑ j, H.L (M i j) * H.B i j

lemma LL (p q : Scalar R A) : Commute (H.L p) (H.L q) :=
  (Commute.all p q).map H.L

lemma TB (f : Vec R A) (i j : R) : Commute (H.T f) (H.B i j) := by
  apply Commute.sum_left
  exact fun a _ => ((H.BL i j _).symm).mul_left (H.BU i j a).symm

lemma JL (M : Matrix R R (Scalar R A)) (p : Scalar R A) : Commute (H.J M) (H.L p) := by
  apply Commute.sum_left
  intro i _
  apply Commute.sum_left
  exact fun j _ => (H.LL _ p).mul_left (H.BL i j p)

lemma T_L (f : K R t) (p : Scalar R A) :
    H.T f.val * H.L p = H.L (transport f.val p) + H.L p * H.T f.val :=
  sub_eq_iff_eq_add.mp (H.TL f p)

lemma Tproduct (f : K R t) (g : Vec R A) :
    H.T f.val * H.T g =
      (∑ i, H.L (transport f.val (g i)) * H.U i) +
      ∑ i, H.L (g i) * H.T f.val * H.U i := by
  change H.T f.val * (∑ i, H.L (g i) * H.U i) = _
  rw [Finset.mul_sum]
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [←mul_assoc,H.T_L,add_mul]

lemma TT (f g : K R t) :
    H.T f.val * H.T g.val - H.T g.val * H.T f.val = H.T (br f.val g.val) := by
  have he :
      (∑ i, H.L (g.val i) * H.T f.val * H.U i) =
      ∑ i, H.L (f.val i) * H.T g.val * H.U i := by
    simp only [T,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [←mul_assoc,←mul_assoc (H.L (f.val a)),(H.LL (g.val b) (f.val a)).eq,
      mul_assoc,mul_assoc,(H.UU a b).eq]
    simp only [mul_assoc]
  rw [H.Tproduct,H.Tproduct,he,add_sub_add_right_eq_sub]
  simp only [T,br,map_sub,sub_mul,Finset.sum_sub_distrib]

lemma TJ (f : K R t) (M : Matrix R R (Scalar R A)) :
    H.T f.val * H.J M - H.J M * H.T f.val = H.J (flowMatrix f.val M) := by
  unfold J
  simp only [Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib,flowMatrix,Matrix.of_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [←mul_assoc,H.T_L,add_mul,mul_assoc (H.L (M a b)),(H.TB f.val a b).eq,
    mul_assoc (H.L (M a b)),add_sub_cancel_right]

lemma JB (M : Matrix R R (Scalar R A)) (a b : R) :
    H.J M * H.B a b - H.B a b * H.J M =
    (∑ i, H.L (M i a) * H.B i b) - ∑ j, H.L (M b j) * H.B a j := by
  unfold J
  simp only [Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
  have he (i j : R) : H.L (M i j) * H.B i j * H.B a b -
      H.B a b * (H.L (M i j) * H.B i j) =
      (if j=a then H.L (M i j) * H.B i b else 0) -
      (if b=i then H.L (M i j) * H.B a j else 0) := by
    rw [←mul_assoc (H.B a b),(H.BL a b _).eq,mul_assoc,mul_assoc,
      ←mul_sub,H.BB,mul_sub,mul_ite,mul_ite,mul_zero]
  simp only [he,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  congr 1
  rw [Finset.sum_comm]
  simp


lemma J_sub (M N : Matrix R R (Scalar R A)) : H.J (M-N) = H.J M - H.J N := by
  simp only [J,Matrix.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib]

lemma JJ (M N : Matrix R R (Scalar R A)) :
    H.J M * H.J N - H.J N * H.J M = H.J (M*N - N*M) := by
  have he : H.J M * H.J N - H.J N * H.J M =
      ∑ a, ∑ b, H.L (N a b) * (H.J M * H.B a b - H.B a b * H.J M) := by
    conv_lhs => arg 1;arg 2;unfold J
    conv_lhs => arg 2;arg 1;unfold J
    simp only [Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [←mul_assoc,(H.JL M _).eq,mul_sub,mul_assoc,mul_assoc]
  rw [he,H.J_sub]
  simp only [H.JB,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib]
  congr 1
  · simp only [J,Matrix.mul_apply,map_sum,map_mul,Finset.sum_mul]
    rw [Finset.sum_comm,Finset.sum_comm (f:=fun i b => ∑ u, H.L (M i u) * H.L (N u b) * H.B i b)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by
      rw [←mul_assoc,(H.LL _ _).eq]
  · simp only [J,Matrix.mul_apply,map_sum,map_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    simp only [mul_assoc]

def rho : K R t →ₗ[A] End A V where
  toFun f := H.T f.val - H.J (jac f.val)
  map_add' f g := by
    simp only [Submodule.coe_add,T,J,jac,Matrix.of_apply,Pi.add_apply,map_add,add_mul,
      Finset.sum_add_distrib]
    abel
  map_smul' c f := by
    simp only [Submodule.coe_smul,T,J,jac,Matrix.of_apply,Pi.smul_apply,Derivation.map_smul,
      map_smul,smul_mul_assoc,Finset.smul_sum,smul_sub,RingHom.id_apply]

lemma rho_apply (f : K R t) : H.rho f = H.T f.val - H.J (jac f.val) := rfl

lemma rho_lie (f g : K R t) :
    H.rho ⁅f,g⁆ = H.rho f * H.rho g - H.rho g * H.rho f := by
  rw [rho_apply,rho_apply,rho_apply,K.bracket,jac_br,H.J_sub,H.J_sub,
    ←H.TT,←H.TJ f,←H.TJ g,←H.JJ]
  simp only [sub_mul,mul_sub]
  abel

end Cell
end HaefligerThurston.Pinned
