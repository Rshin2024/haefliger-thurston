import BridgeInsert

/-! The first row prescription and its three bounds, with the
vertical differential as leading part. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}


namespace Acyclic
variable (Y : Matrix (shape G) l) (X : Matrix (shape G) h) {j : J} (e : l j=0)
    {g : I × J → Col (I × J) G}
open scoped Classical

def trial (j : J) (a : I × J) :=
  if a.2=j then insertAt j (X.row a.1) else front h Y a

lemma trial_keeps (j : J) : Keeps j X (trial Y X j) := fun _ => ite_eq_left rfl

include e

lemma trial_dec : Decreases (ht h l) (trial Y X j) := by
  rintro ⟨i,k⟩
  dsimp only [trial,ht]
  split
  · rename_i t;subst k
    rw [e,add_zero]
    exact insert_low e (X.small i)
  · exact front_decrease h Y (i,k)

lemma trial_wt : Weights (shape G) (ht h l) (trial Y X j) := by
  rintro ⟨i,k⟩
  dsimp only [trial,ht]
  split
  · rename_i t;subst k
    rw [e,add_zero]
    exact insert_gr e (X.homogeneous i)
  · exact front_weight h Y (i,k)

lemma trial_prior : Below h Y (trial Y X j) := by
  rintro ⟨i,k⟩
  dsimp only [trial]
  split
  · rename_i t;subst k
    dsimp only [front]
    rw [zero_row Y e,map_zero,map_zero,sub_zero]
    exact insert_old _ (X.small i)
  · rw [sub_self];exact AddSubgroup.zero_mem _

lemma trial_old (q : Below h Y g) (u : Keeps j X g) (a : I × J) :
    run h l g (trial Y X j a) ∈ low (Normal G) (old h) (old h a) := by
  obtain ⟨i,k⟩ := a
  dsimp only [trial]
  split
  · rename_i t;subst k
    rw [←u i,u.cycle e];exact AddSubgroup.zero_mem _
  · have v : front h Y (i,k) ∈ low (Normal G) (old h) (h i+1) :=
      sign_mem _ (col_old (Nat.lt_succ_self (h i)) _)
    have d := prior_run q v
    rwa [d0_front,sub_zero] at d

end Acyclic
end HaefligerThurston.Wall.Tuples.Bridge
