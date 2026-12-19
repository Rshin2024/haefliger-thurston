import WallTestRows

/-! A single right multiplication and the full module differential
have linear cost in the size of their input. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {F G I J : Type} [Monoid F] [Monoid G] {h : I → ℕ} {l : J → ℕ}
    {n m p q d r k u v : ℕ} 

namespace Test
variable {S : Test I F} {T : Test J G} {x : Col I F} {y : Col J G}
    {X : Matrix (shape F) h} {Y : Matrix (shape G) l} 
    {s : Mark X} {t : Mark Y} {A : Contraction s} {B : Contraction t}


lemma right (u : S.list h k n m x) {a : Normal F} (v : S.cloud.entry k r a) :
    S.list h (k+1) (n+r) (m*2^(n+r)) (act a x) := by
  apply u.map
  rintro _ ⟨i,b,j,c,w,e,rfl⟩
  rw [act_single]
  exact (on_one (h:=h) (n:=n+r) (S.weaken (Nat.le_succ _) c) (by omega)
    (entry_mul w v)).enlarge (Nat.pow_le_pow_right (by decide) (by omega))

def edgeCost (p d : ℕ) := (p*d) * 2^p

lemma edge (a : S.rows X p d) (t : n ≤ p) (v : S.item h k n x) :
    S.list h (k+2) (n-1) (edgeCost p d) (extend X.row x) := by
  obtain ⟨i,b,j,c,w,e,rfl⟩ := v
  rw [extend_single]
  by_cases z : h i = 0
  · rw [zero_row X z,map_zero];exact Terms.empty
  have l : h i ≤ p := by omega
  have u := right (a _ _ l c) (entry_raise (Nat.le_succ k) w)
  rw [show h i-1+j=n-1 by omega] at u
  exact u.enlarge (Nat.mul_le_mul (Nat.mul_le_mul_right _ l)
    (Nat.pow_le_pow_right (by decide) (by omega)))

def diffCost (p d : ℕ) := p+1+edgeCost p d

lemma one_boundary (a : S.rows X p d) (t : n ≤ p) (v : S.item h k n x) :
    S.list h (k+2) (n-1) (diffCost p d) (X.d x) := by
  rw [Matrix.d,total,AddMonoidHom.add_apply,diffCost]
  refine Terms.add ?_ (edge a t v)
  obtain ⟨i,b,j,c,w,e,rfl⟩ := v
  rw [primary,diag_single,AddMonoidHom.comp_apply]
  by_cases z : j=0
  · subst j
    rw [(shape F).bottom (entry_degree w),map_zero,single_zero]
    exact Terms.empty
  exact raise_cost (by omega) (by omega)
    (on_one (h:=h) (n:=n-1) c (by omega) ((entry_d w).signed _))

theorem many_boundary (a : S.rows X p d) (t : n ≤ p) (v : S.list h k n m x) :
    S.list h (k+2) (n-1) (m*diffCost p d) (X.d x) := v.map _ (fun _ => one_boundary a t)

end Test
end HaefligerThurston.Wall.Tuples
