import BridgeRateParts

/-! Explicit scale and width bounds on the refined resolution and on
the chain map back to the old resolution. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {m n k p r q v : ℕ} {i : I} {j : J}
     {d f : Bool}

namespace Scale
variable {R : Scale G} {z y : Normal G} {o : Bool}
    {L T : Set G}

variable {x x' : Col I G} {y' : Col J G} {S : Tags I} {V : Tags J}
    {τ : I → Bool} {η : J → Bool}

open Relative
variable {Y : Matrix (shape G) l} {W : Acyclic Y} {w : Col (I × J) G}
    {t s : Pin (I × J) G}

variable {g : I × J → Col (I × J) G}

variable {X : Matrix (shape G) h} {b' : Mark Y} {A : Contraction b'}
    (lcl : R.Local A V p) (room : R.Room p)
    (prior : R.Rows S h (fun _ => false) X.row p 0)


namespace Local
include lcl room prior

theorem compare (a : R.After S V h l k n w) (u : n < p) :
    R.Before S h (k+expense p+3) n ((change X A).compare w) := by
  have g := (lcl.bulk_rows room prior).many_d (change X A).bulk.small (into_new a) room u
  exact out_old g

theorem new_d (a : R.After S V h l k n w) (u : n < p) :
    R.After S V h l (k+expense p+3) (n-1) ((change X A).matrix.d w) := by
  have g := (lcl.bulk_rows room prior).many_d (change X A).bulk.small (into_new a) room u
  rw [Extension.matrix_d,Extension.newD_val]
  exact Terms.neg (out_new g)

theorem fields (a : R.After S V h l k n w) (u : n < p) :
    R.Before S h (k+(expense p+3)) n ((change X A).compare w) ∧
    R.After S V h l (k+(expense p+3)) (n-1) ((change X A).matrix.d w) := by
  rw [←add_assoc]
  exact ⟨lcl.compare room prior a u,lcl.new_d room prior a u⟩

theorem change_rows {t : I × J} (u : ht h l t < p) (a : (joint S V).ok k t) :
    R.Before S h (k+(expense p+3)) (ht h l t) ((change X A).compare (node G t)) ∧
    R.After S V h l (k+(expense p+3)) (ht h l t-1) ((change X A).matrix.row t) := by
  rw [←node_d (change X A).matrix]
  exact lcl.fields room prior (single_batch (slot.node a)) u

end Local
end Scale
end HaefligerThurston.Wall.Tuples.Bridge
