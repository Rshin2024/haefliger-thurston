import WallBatch

/-! Uniform exponents for differentials on partial semifree modules. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G B I J : Type} [Monoid G] [Monoid B]
    {h : I → ℕ} {l : J → ℕ} {n m r k q p : ℕ}
    {X : Matrix (shape G) l} {Y : Matrix (shape B) h}
    {φ : Map (shape G) (shape B)}

variable {M t w v a d : ℕ} {S : Test I B} {T : Test J G}

namespace Test
variable {x y : Col I B} {g : I → Col I B}

lemma constant_le (M i : ℕ) : i ≤ (M+2)^i :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)

lemma rows_limited (M : ℕ) (a : S.rows Y p d) :
    S.limited h Y.row M p (1+p*d) := by
  intro k i t b
  have e : h i*d ≤ (M+2)^(1+p*d) :=
    (Nat.mul_le_mul_right d t).trans ((Nat.le_add_left _ _).trans (constant_le _ _))
  exact raise_cost (by omega) e (a _ _ t b)

lemma right_batch (u : S.batch h M k n t x) {b : Normal B} (e : S.cloud.entry k r b) :
    S.batch h M k (n+r) (t+(n+r+1)) (Wall.act b x) := by
  have v := right (m:=(M+2)^t) u (entry_raise (Nat.le_add_right _ t) e)
  rw [batch,pow_add]
  exact raise_cost (by omega) (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left (show 2≤M+2 by omega) (n+r)).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))) v

lemma edge_batch (dg : Decreases h g) (a : S.limited h g M p t)
    (e : n ≤ p) (b : S.item h k n x) :
    S.batch h M k (n-1) (t+(p+1)) (extend g x) := by
  obtain ⟨i,z,r,c,w,q,rfl⟩ := b
  rw [extend_single]
  by_cases l : h i = 0
  · have v := dg i
    rw [l] at v
    rw [low_zero v,map_zero]
    exact batch_zero ..
  have s := right_batch (a k i (by omega) c) w
  rw [show h i-1+r=n-1 by omega] at s
  exact promoted (by omega) s

lemma primary_batch (M : ℕ) (e : n ≤ p) (b : S.item h k n x) :
    S.batch h M k (n-1) (p+1) (primary (ringData B) h x) := by
  obtain ⟨i,z,r,c,w,q,rfl⟩ := b
  rw [primary,diag_single,AddMonoidHom.comp_apply]
  by_cases t : r = 0
  · subst r
    rw [(shape B).bottom (entry_degree w),map_zero,single_zero]
    exact batch_zero ..
  exact raise_cost (by omega) ((show r+1 ≤ p+1 by omega).trans (constant_le _ _))
    (on_one (h:=h) (n:=n-1) c (by omega) ((entry_d w).signed _))

def derive (p t : ℕ) := p+1+(t+(p+1))+1

lemma differential_one (dg : Decreases h g) (a : S.limited h g M p t)
    (e : n ≤ p) (b : S.item h k n x) :
    S.batch h M k (n-1) (derive p t) (total (ringData B) h g x) :=
  sum (primary_batch M e b) (edge_batch dg a e b)

lemma differential (dg : Decreases h g) (a : S.limited h g M p t)
    (e : n ≤ p) (b : S.batch h M k n v x) :
    S.batch h M k (n-1) (v+derive p t) (total (ringData B) h g x) :=
  through b _ (fun _ => differential_one dg a e)

end Test
end HaefligerThurston.Wall.Tuples
