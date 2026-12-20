import BridgeExtension

/-! The quotient differential satisfies Leibniz, and the comparison
is linear over the full chain algebra. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

variable {w : Col (I × Option J) G}

namespace Extension
variable (E : Extension X l)


lemma commutes_grade (e : z ∈ graded (shape G) (ht h l) n) (v : Normal G) :
    E.compare (Wall.act v z) = Wall.act v (E.compare z) := by
  rw [compare_val,compare_val,target_act,Matrix.d,total_right (target_grade e),
    map_add,back_act,back_act,old_new,map_zero,add_zero]

lemma commutes (z : Col (I × J) G) (v : Normal G) :
    E.compare (Wall.act v z) = Wall.act v (E.compare z) := by
  apply sub_eq_zero.mp
  change z ∈ (E.compare.comp (Wall.act v) - (Wall.act v).comp E.compare).ker
  apply Coords.graded_all (h:=ht h l)
  intro n x u
  exact sub_eq_zero.mpr (E.commutes_grade u v)

lemma new_act (e : z ∈ graded (shape G) (ht h l) n) (v : Normal G) :
    E.newD (Wall.act v z) =
      Wall.act v (E.newD z) + Wall.act (sign _ n ((ringData G).d v)) z := by
  rw [newD_val,newD_val,target_act,Matrix.d,total_right (target_grade e),map_add,
    forth_act,forth_act,new_new,sign_succ,map_neg,neg_add]
  have t (u : Normal G) : Wall.act (-u) z = -Wall.act u z := map_neg (actBy z) u
  rw [t,neg_neg]

def entries (a : I × J) := E.newD (node G a)

lemma entries_weight : Weights (shape G) (ht h l) E.entries :=
  fun _ => E.lower (node_grade _ _ _)

lemma entries_small : Decreases (ht h l) E.entries := by
  intro a
  apply AddSubgroup.neg_mem
  apply forth_low
  have u := E.bulk.grade (target_grade (node_grade G (ht h l) a))
  exact depth u

lemma entries_apply (z : Col (I × J) G) :
    total (ringData G) (ht h l) E.entries z = E.newD z := by
  apply column_eq
  intro t _
  have g := E.new_act (node_grade G (ht h l) t) (z t)
  rw [act_node,act_node] at g
  rw [total_single,g,add_comm]
  rfl

def matrix : Matrix (shape G) (ht h l) where
  row := E.entries
  small := E.entries_small
  homogeneous := E.entries_weight
  flat i := by rw [E.entries_apply];exact E.square _

lemma matrix_d (z : Col (I × J) G) : E.matrix.d z = E.newD z := E.entries_apply _

theorem compare_chain (z : Col (I × J) G) :
    X.d (E.compare z) = E.compare (E.matrix.d z) := by rw [E.matrix_d,E.chain]

end Extension
end HaefligerThurston.Wall.Tuples.Bridge
