import BridgeChange

/-! The comparison lifts the identity on the augmentations. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

variable {w : Col (I × Option J) G}

variable (b : Mark X) {a : Mark Y} (A : Contraction a)

lemma compare_zero (i : I) (f : h i = 0) :
    (change X A).compare (node G (i,a.at0)) = node G i := by
  have t := compare_lead X A i a.at0
  rw [f] at t
  have q := sub_eq_zero.mp (low_zero t)
  rw [recipe,ite_eq_left a.low0] at q
  exact q

lemma compare_node (i : I) (j : J) :
    b.eps ((change X A).compare (node G (i,j))) =
      weight (ringData G) (b.at0,a.at0) (node G (i,j)) := by
  by_cases e : (b.at0,a.at0) = (i,j)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rw [compare_zero _ _ b.low0]
    exact b.base_eps.trans (weight_base _ _).symm
  · have t : 0 < ht h l (i,j) := by
      by_contra! t
      dsimp [ht] at t
      exact e (Prod.ext ((b.unique i).mp (by omega)).symm ((a.unique j).mp (by omega)).symm)
    have u := (change X A).homogeneous (node_grade G (ht h l) (i,j))
    obtain ⟨k,p⟩ := Nat.exists_eq_succ_of_ne_zero t.ne'
    rw [p] at u
    rw [b.eps_positive u,weight_val,node,single_eq_of_ne e,map_zero]

lemma compare_eps (z : Col (I × J) G) :
    b.eps ((change X A).compare z) = weight (ringData G) (b.at0,a.at0) z := by
  induction z using Finsupp.induction with
  | zero => simp
  | single_add u v _ _ _ ih =>
    obtain ⟨i,j⟩ := u
    rw [map_add,map_add,ih,map_add,←act_node,Extension.commutes,b.eps_act,
      compare_node,weight_act]

def refinedMark : Mark (change X A).matrix where
  at0 := (b.at0,a.at0)
  unique i := by rcases i with ⟨i,j⟩;simp [ht,b.unique,a.unique]
  cycles u := by
    intro v t
    have f : v = (b.at0,a.at0) := (Tensor.bottom b a v).mp t
    rw [f]
    change weight (ringData G) (b.at0,a.at0) _ = _
    rw [←compare_eps b A,←node_d,←Extension.compare_chain,b.eps_d]

end HaefligerThurston.Wall.Tuples.Bridge
