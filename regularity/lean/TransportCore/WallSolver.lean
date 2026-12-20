import TransportCore.WallVertical

/-! A finite triangular perturbation of the vertical contraction.
The solver is an additive operation on the whole free module. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}

open FiniteOrderTools.Refinement
variable {R : Type} [Ring R] {D : DGA A} {C : DGA R}
    {L : Shape D} {M : Shape C} {h : I → ℕ} {n r : ℕ} {z : I →₀ A}
    {g : I → I →₀ A}


namespace Split
variable {φ : Map L M} (b : Split φ)

def remain (h : I → ℕ) (g : I → I →₀ A) :=
  AddMonoidHom.id _ - (total D h g).comp (b.vertical h)

def solve (h : I → ℕ) (g : I → I →₀ A) : ℕ → (I →₀ A) →+ (I →₀ A)
  | 0 => 0
  | t+1 => b.vertical h + (solve h g t).comp (b.remain h g)

lemma remain_value (h : I → ℕ) (g : I → I →₀ A) (z : I →₀ A) :
    b.remain h g z = z - total D h g (b.vertical h z) := rfl

lemma step_value (h : I → ℕ) (g : I → I →₀ A) (z : I →₀ A) (t : ℕ) :
    b.solve h g (t+1) z = b.vertical h z + b.solve h g t (b.remain h g z) := by
  rw [solve];rfl

lemma remain_graded (a : z ∈ graded L h n) (dg : Decreases h g) (wg : Weights L h g) :
    b.remain h g z ∈ graded L h n :=
  (graded L h n).sub_mem a (total_graded dg wg (b.vertical_graded a))

lemma solve_graded (a : z ∈ graded L h n) (dg : Decreases h g) (wg : Weights L h g)
    (t : ℕ) : b.solve h g t z ∈ graded L h (n+1) := by
  induction t generalizing z with
  | zero => rw [solve,AddMonoidHom.zero_apply];exact AddSubgroup.zero_mem _
  | succ t ih =>
    rw [step_value]
    exact AddSubgroup.add_mem _ (b.vertical_graded a) (ih (b.remain_graded a dg wg))

lemma solve_low (a : z ∈ low A h r) (dg : Decreases h g) (t : ℕ) :
    b.solve h g t z ∈ low A h r := by
  induction t generalizing z with
  | zero => rw [solve,AddMonoidHom.zero_apply];exact AddSubgroup.zero_mem _
  | succ t ih =>
    rw [step_value]
    have k := b.vertical_low a
    have e : b.remain h g z ∈ low A h r := by
      rw [remain_value]
      exact (low A h r).sub_mem a (total_low D dg k)
    exact (low A h r).add_mem k (ih e)

lemma solve_project (h : I → ℕ) (g : I → I →₀ A) (t : ℕ) (z : I →₀ A) :
    φ.send (b.solve h g t z) = 0 := by
  induction t generalizing z with
  | zero => simp [solve]
  | succ t ih => rw [step_value,map_add,vertical_send,ih,add_zero]

lemma descend (a : z ∈ low A h (r+1)) (dg : Decreases h g) (k : φ.send z = 0)
    (c : total D h g z = 0) : b.remain h g z ∈ low A h r := by
  have e : primary D h z = -extend g z := eq_neg_of_add_eq_zero_left c
  have q := b.vertical_contract h k
  rw [e,map_neg] at q
  have u : b.remain h g z = -b.vertical h (extend g z) - extend g (b.vertical h z) := by
    rw [remain_value,total,AddMonoidHom.add_apply,eq_sub_of_add_eq q]
    abel
  rw [u]
  exact (low A h r).sub_mem ((low A h r).neg_mem (b.vertical_low (extension_low dg a)))
    (extension_low dg (b.vertical_low a))

theorem solve_kernel (dg : Decreases h g) (wg : Weights L h g)
    {g' : I → I →₀ R} (e : ∀ i, h i < r → φ.send (g i) = g' i)
    (p : Flat D h g r) (a : z ∈ low A h r) (k : φ.send z = 0)
    (c : total D h g z = 0) : total D h g (b.solve h g r z) = z := by
  induction r generalizing z with
  | zero => rw [low_zero a,map_zero,map_zero]
  | succ r ih =>
    have v := b.vertical_low a
    have t := b.descend a dg k c
    have q : φ.send (b.remain h g z) = 0 := by
      rw [remain_value,map_sub,k,φ.send_total e v,vertical_send,map_zero,sub_zero]
    have j : total D h g (b.remain h g z) = 0 := by
      rw [remain_value,map_sub,c,total_sq dg wg p v,sub_zero]
    rw [step_value,map_add,ih (fun i l => e i (by omega)) (fun i l => p i (by omega)) t q j,
      remain_value,add_sub_cancel]

end Split
end FiniteOrderTools.Wall
