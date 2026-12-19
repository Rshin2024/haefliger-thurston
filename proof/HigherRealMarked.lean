import HigherRealRepresentation

/-!
# The actual direction-marker module

One Euler equation per field direction selects the weight-one
coefficient space. In characteristic zero this is precisely the span
of normal symbols with one occurrence of each direction marker.
-/

noncomputable section
namespace HaefligerThurston.Pinned
open Module MvPolynomial

variable {A R J : Type} [CommRing A] [Fintype R]

def euler (c : Option J) : Ops R J A :=
  ∑ a, Op.unit (m c a) (m c a)

def Marked (R : Type) [Fintype R] (_τ : Option J → Aˣ) : Submodule A (Coeff R J A) where
  carrier := {v | ∀ c : Option J, euler c v = v}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun hv hw c => by rw [map_add,hv c,hw c]
  smul_mem' := fun a _ hv c => by rw [map_smul,hv c]

namespace Marked
variable (τ : Option J → Aˣ)

def restrict (W : Ops R J A) (h : ∀ c, Commute (euler c) W) : End A (Marked R τ) :=
  W.restrict (fun v hv c => by
    change euler c (W v) = W v
    rw [←End.mul_apply,(h c).eq,End.mul_apply,hv c])

lemma euler_rightY (d : J) (b : R) (c : Option J) :
    Commute (euler c) (Ops.rightY d b : Ops R J A) :=
  Commute.sum_left _ _ _ fun _ _ => Op.unit_M (by simp [m,y])

lemma euler_rightD (d : J) (b : R) (c : Option J) :
    Commute (euler c) (Ops.rightD d b : Ops R J A) :=
  Commute.sum_left _ _ _ fun _ _ =>
    (Op.unit_M (by simp [m,u])).sub_right (Op.unit_D (by simp [m,y]))

def rightY (a : R) (c : J) : End A (Marked R τ) :=
  restrict τ (Ops.rightY c a) (euler_rightY c a)

def rightD (a : R) (c : J) : End A (Marked R τ) :=
  restrict τ (Ops.rightD c a) (euler_rightD c a)

variable [DecidableEq R]

lemma euler_unit (c d : Option J) (a b : R) :
    Commute (euler c) (Op.unit (m d a) (m d b) : Ops R J A) := by
  classical
  by_cases h : c=d
  · subst d
    apply sub_eq_zero.mp
    unfold euler
    rw [Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib]
    simp [Op.unit_bracket,m,Finset.sum_sub_distrib]
  · exact Commute.sum_left _ _ _ fun _ _ =>
      Op.unit_unit (by simp [m,h]) (by simp [m,h])

lemma euler_central (c d : Option J) : Ops.Central d (euler c : Ops R J A) := by
  refine ⟨?_,?_,fun a b => ?_⟩
  · intro b
    cases d with
    | none => simp [Ops.Y]
    | some d => exact Commute.sum_left _ _ _ fun _ _ =>
        (Op.unit_M (by simp [m,y])).sub_right (Op.unit_D (by simp [m,u]))
  · intro b
    cases d with
    | none => simp [Ops.U]
    | some d => exact Commute.sum_left _ _ _ fun _ _ => Op.unit_M (by simp [m,u])
  · exact (Op.comm_shift _ _ (euler_unit c d a b).symm _).symm

variable [Fintype J]

lemma euler_rho (f : K R (τ none : A)) (c : Option J) :
    Commute (euler c) (Ops.rho τ f) := by
  rw [Ops.rho,LinearMap.sum_apply]
  exact Commute.sum_right _ _ _ fun d _ => Ops.central_cell τ (euler_central c d) f

instance : LieRingModule (K R (τ none : A)) (Marked R τ) where
  bracket f v := restrict τ (Ops.rho τ f) (euler_rho τ f) v
  add_lie f g v := Subtype.ext (show Ops.rho τ (f+g) v.val =
      Ops.rho τ f v.val + Ops.rho τ g v.val by rw [map_add,LinearMap.add_apply])
  lie_add f v w := Subtype.ext (map_add (Ops.rho τ f) v.val w.val)
  leibniz_lie f g v := Subtype.ext (show
      Ops.rho τ f (Ops.rho τ g v.val) =
        Ops.rho τ ⁅f,g⁆ v.val + Ops.rho τ g (Ops.rho τ f v.val) by
    rw [Ops.rho_lie,LinearMap.sub_apply,End.mul_apply,End.mul_apply,sub_add_cancel])

instance : LieModule A (K R (τ none : A)) (Marked R τ) where
  smul_lie a f v := Subtype.ext (show Ops.rho τ (a • f) v.val = a • Ops.rho τ f v.val by
    rw [map_smul,LinearMap.smul_apply])
  lie_smul a f v := Subtype.ext (map_smul (Ops.rho τ f) a v.val)

lemma act (f : K R (τ none : A)) (v : Marked R τ) :
    (⁅f,v⁆ : Marked R τ).val = Ops.rho τ f v.val := rfl

lemma Y_comm (a : R) (c : J) (f : K R (τ none : A)) (v : Marked R τ) :
    rightY τ a c ⁅f,v⁆ = ⁅f,rightY τ a c v⁆ :=
  Subtype.ext (LinearMap.congr_fun (Ops.rho_rightY τ f c a).eq v.val)

lemma D_comm (a : R) (c : J) (f : K R (τ none : A)) (v : Marked R τ) :
    rightD τ a c ⁅f,v⁆ = ⁅f,rightD τ a c v⁆ :=
  Subtype.ext (LinearMap.congr_fun (Ops.rho_rightD τ f c a).eq v.val)

end Marked
end HaefligerThurston.Pinned
