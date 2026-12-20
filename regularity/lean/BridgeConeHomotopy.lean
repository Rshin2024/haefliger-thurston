import BridgeLocal

/-! An explicit degree-one operator on both parts of the local cone. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor
variable {G I J : Type} [Monoid G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G}

variable {w : Col (Option I) G} {v : Normal G}

variable {a : Mark X} (A : Contraction a)

def downH (a : Mark X) : Normal G →+ Col (Option I) G where
  toFun y := ground I (cone 1 y) + eps G y • suspend a.base
  map_zero' := by simp
  map_add' x y := by rw [map_add,map_add,map_add,add_smul];abel

def upH : Col I G →+ Col (Option I) G :=
  (ground I).comp ((cone 1).comp ((ψ X).comp A.H)) - suspend.comp A.H

def H := together (downH a) (upH A)

lemma H_ground (y : Normal G) :
    H A (ground I y) = ground I (cone 1 y) + eps G y • suspend a.base := at_ground .. 

lemma H_up (x : Col I G) :
    H A (suspend x) = ground I (cone 1 (ψ X (A.H x))) - suspend (A.H x) := at_susp ..

lemma eps_H (x : Col I G) : a.eps (A.H x) = 0 := by
  rw [←AddMonoidHom.comp_apply]
  apply AddMonoidHom.mem_ker.mp
  apply Coords.graded_all (h:=h)
  exact fun _ _ u => a.eps_positive (A.degree u)

lemma H_ground_d (y : Normal G) :
    (coneMatrix a).d (H A (ground I y)) + H A ((coneMatrix a).d (ground I y)) = ground I y := by
  rw [H_ground,map_add,map_zsmul,ground_d,suspend_d,ψ_base,a.base_d,map_zero,sub_zero,
    ground_d,H_ground,eps_d,zero_smul,add_zero,add_right_comm,←map_add,cone_one,
    map_sub,map_zsmul,sub_add_cancel]

lemma cone_unit : cone (1:G) (1:Normal G) = 0 := by
  change cone _ (simplex [1]) = _
  rw [cone_simplex]
  exact simplex_degenerate (.repeated ..)

lemma H_up_d (x : Col I G) :
    (coneMatrix a).d (H A (suspend x)) + H A ((coneMatrix a).d (suspend x)) = suspend x := by
  have q := cone_one (ψ X (A.H x))
  rw [ψ_chain a,ψ_eps a,eps_H A,zero_smul,sub_zero] at q
  have e := A.contraction x
  rw [eq_sub_of_add_eq e] at q
  simp only [map_sub,map_zsmul,ψ_base,cone_unit,smul_zero,sub_zero] at q
  rw [H_up,map_sub,ground_d,suspend_d,suspend_d,map_sub,H_ground,H_up,ψ_eps a,
    eq_sub_of_add_eq q,eq_sub_of_add_eq e]
  simp only [map_sub,map_zsmul]
  abel

end HaefligerThurston.Wall.Tuples.Bridge
