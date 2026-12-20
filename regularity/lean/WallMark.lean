import WallBar
import WallCarry

/-! A distinguished generator in degree zero, its augmentation,
and an augmented contraction as a complex of abelian groups. -/
noncomputable section
namespace HaefligerThurston.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}

open HaefligerThurston.Refinement
variable {R : Type} [Ring R] {D : DGA A} {C : DGA R}
    {L : Shape D} {M : Shape C} {h : I → ℕ} {n r : ℕ} {z : I →₀ A}
    {g : I → I →₀ A}



def weight (D : DGA A) (i : I) : (I →₀ A) →+ ℤ where
  toFun z := D.e (z i)
  map_zero' := by simp
  map_add' v w := by simp

lemma weight_val (D : DGA A) (i : I) (v : I →₀ A) :
    weight D i v = D.e (v i) := rfl

open scoped Classical

lemma weight_single (D : DGA A) (i j : I) (a : A) :
    weight D i (single j a) = if i=j then D.e a else 0 := by
  rw [weight_val]
  split
  · rename_i e;subst j;rw [single_eq_same]
  · rename_i e;rw [single_eq_of_ne e,map_zero]

lemma weight_act (D : DGA A) (i : I) (v : I →₀ A) (x : A) :
    weight D i (act x v) = weight D i v * D.e x := by
  rw [weight_val,act_coeff,map_mul,weight_val]

lemma weight_base (D : DGA A) (i : I) : weight D i (single i 1) = 1 := by
  rw [weight_val,single_eq_same,map_one]

structure Mark (X : Matrix L h) where
  at0 : I
  unique : ∀ i, h i = 0 ↔ i = at0
  cycles : ∀ i, Matrix.Reduced D h (X.row i)

namespace Mark
variable {X : Matrix L h} (a : Mark X)

def eps := weight D a.at0
def base : I →₀ A := single a.at0 1

lemma low0 : h a.at0 = 0 := (a.unique _).mpr rfl

lemma base_gr : a.base ∈ graded L h 0 :=
  single_degree _ _ a.low0 L.unit

lemma base_d : X.d a.base = 0 := by
  rw [Matrix.d]
  exact total_bottom X.small a.base_gr

lemma base_eps : a.eps a.base = 1 := weight_base _ _

lemma reduced : Matrix.Reduced D h z ↔ a.eps z = 0 := by
  constructor
  · exact fun u => u _ a.low0
  · intro e i l
    rw [(a.unique i).mp l]
    exact e

lemma eps_act (x : A) (v : I →₀ A) : a.eps (act x v) = a.eps v * D.e x := weight_act _ _ _ _

lemma eps_d (x : I →₀ A) : a.eps (X.d x) = 0 := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i y _ _ _ ih =>
    rw [map_add,map_add,ih,add_zero,Matrix.d,total_single,map_add,
      eps_act,(a.reduced.mp (a.cycles i)),zero_mul,add_zero,eps,weight_val]
    by_cases e : a.at0 = i
    · subst i;rw [single_eq_same,a.low0,sign_zero,D.kills]
    · rw [single_eq_of_ne e,map_zero]

lemma eps_positive (v : z ∈ graded L h (n+1)) : a.eps z = 0 := by
  have e := piece_value v a.at0
  rw [part,a.low0,ite_eq_left (Nat.zero_le _),Nat.sub_zero] at e
  exact L.positive e

end Mark

structure Contraction {X : Matrix L h} (a : Mark X) where
  H : (I →₀ A) →+ (I →₀ A)
  degree : ∀ {n x}, x ∈ graded L h n → H x ∈ graded L h (n+1)
  base : H a.base = 0
  contraction : ∀ x, X.d (H x) + H (X.d x) = x - a.eps x • a.base

end HaefligerThurston.Wall
