import FiniteDirect.SumBase
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Tactic.Abel

/-!
# Central extensions from normalized cocycles

The coefficient group is an arbitrary abelian group. None of the
laws imposes any continuity on lifts or on the coefficients.
-/
noncomputable section
open scoped commutatorElement
namespace FiniteOrderTools.Local
open FiniteOrderTools.Summation

variable {K A : Type} [Group K] [AddCommGroup A]

structure Cocycle (K A : Type) [Group K] [AddCommGroup A] where
  c : K → K → A
  left : ∀ g, c 1 g = 0
  right : ∀ g, c g 1 = 0
  law : ∀ g h k, c g h + c (g*h) k = c h k + c g (h*k)

structure Point (C : Cocycle K A) where
  z : A
  x : K

namespace Point
variable {C : Cocycle K A}

@[ext] theorem eq {p q : Point C} (a : p.z = q.z) (b : p.x = q.x) : p = q := by
  cases p; cases q; congr

instance : Group (Point C) where
  one := ⟨0,1⟩
  mul p q := ⟨p.z + q.z + C.c p.x q.x, p.x*q.x⟩
  inv p := ⟨-p.z-C.c p.x⁻¹ p.x, p.x⁻¹⟩
  mul_assoc p q r := by
    apply eq
    · change p.z + q.z + C.c p.x q.x + r.z + C.c (p.x*q.x) r.x =
        p.z + (q.z + r.z + C.c q.x r.x) + C.c p.x (q.x*r.x)
      rw [show C.c p.x q.x = C.c q.x r.x + C.c p.x (q.x*r.x) - C.c (p.x*q.x) r.x
        from eq_sub_of_add_eq (C.law p.x q.x r.x)]
      abel
    · exact mul_assoc p.x q.x r.x
  one_mul p := by
    apply eq
    · change 0 + p.z + C.c 1 p.x = p.z
      rw [C.left,zero_add,add_zero]
    · exact one_mul p.x
  mul_one p := by
    apply eq
    · change p.z + 0 + C.c p.x 1 = p.z
      rw [C.right,add_zero,add_zero]
    · exact mul_one p.x
  inv_mul_cancel p := by
    apply eq
    · change -p.z - C.c p.x⁻¹ p.x + p.z + C.c p.x⁻¹ p.x = 0
      abel
    · exact inv_mul_cancel p.x

@[simp] lemma mul_z (p q : Point C) : (p*q).z = p.z + q.z + C.c p.x q.x := rfl
@[simp] lemma mul_x (p q : Point C) : (p*q).x = p.x*q.x := rfl
@[simp] lemma one_z : (1 : Point C).z = 0 := rfl
@[simp] lemma one_x : (1 : Point C).x = 1 := rfl
end Point

namespace Cocycle
variable (C : Cocycle K A)

def extension : Central (Point C) K where
  p := ⟨⟨Point.x,rfl⟩,fun _ _ => rfl⟩
  onto x := ⟨⟨0,x⟩,rfl⟩
  central {p} h q := by
    change p.x = 1 at h
    unfold Commute SemiconjBy
    apply Point.eq
    · simp [h,C.left,C.right,add_comm]
    · simp [h]

def IsLift (T : MulAut K) (d : K → A) : Prop :=
  ∀ x y, C.c (T x) (T y) - C.c x y = d (x*y) - d x - d y

def send (T : MulAut K) (d : K → A) (h : C.IsLift T d) : MulAut (Point C) where
  toFun p := ⟨p.z+d p.x, T p.x⟩
  invFun p := ⟨p.z-d (T.symm p.x), T.symm p.x⟩
  left_inv p := by simp
  right_inv p := by simp
  map_mul' p q := by
    apply Point.eq
    · change (p*q).z + d (p*q).x = (p.z+d p.x) + (q.z+d q.x) + C.c (T p.x) (T q.x)
      rw [Point.mul_z,Point.mul_x,sub_eq_iff_eq_add.mp (h p.x q.x)]
      abel
    · exact map_mul T _ _

theorem covering (T : MulAut K) {d : K → A} (h : C.IsLift T d) :
    C.extension.Covers T (C.send T d h) := by
  have hd := h 1 1
  simp only [map_one,C.left,sub_self,mul_one,zero_sub,zero_eq_neg] at hd
  constructor
  · intro p hp
    change p.x = 1 at hp
    change Point.mk (C:=C) (p.z + d p.x) (T p.x) = p
    apply Point.eq <;> simp [hp,hd]
  · intro x; rfl

theorem primitive (s : K →* Point C) (h : Function.RightInverse s C.extension.p) :
    ∃ f : K → A, f 1 = 0 ∧ ∀ x y, f (x*y) = f x + f y + C.c x y := by
  have hx (x : K) : (s x).x = x := h x
  exact ⟨fun x => (s x).z, by simp, fun x y => by simp only [map_mul,Point.mul_z,hx]⟩

theorem primitive_from_moves (F : Type) [Group F] (S : Set (MulAut K)) (hp : Perfect K)
    (traces : ∀ l : Word K, val l = 1 → Nonempty (BaseTrace F S l))
    (lifts : ∀ T ∈ S, ∃ d, C.IsLift T d) :
    ∃ f : K → A, f 1 = 0 ∧ ∀ x y, f (x*y) = f x + f y + C.c x y := by
  apply (show (∃ s, Function.RightInverse (s : K →* Point C) C.extension.p) → _ from
    fun hs => hs.elim (fun s h => C.primitive s h))
  apply split_of_base_traces F S hp traces
  intro T ht
  obtain ⟨d,h⟩ := lifts T ht
  exact ⟨_,C.covering T h⟩
end Cocycle
end FiniteOrderTools.Local
