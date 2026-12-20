import BridgeSolve

/-! The old module is inserted unchanged over a chosen vertical
generator of degree zero. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

variable {j : J} {g : I × J → Col (I × J) G}

def insertAt (j : J) : Col I G →+ Col (I × J) G :=
  liftAddHom (fun i => singleAddHom (i,j))

lemma insert_single (j : J) (i : I) (v : Normal G) :
    insertAt j (single i v) = single (i,j) v := liftAddHom_apply_single _ _ _

lemma insert_act (j : J) (x : Col I G) (a : Normal G) :
    insertAt j (Wall.act a x) = Wall.act a (insertAt j x) := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i v _ _ _ ih =>
    rw [map_add,map_add,ih,map_add (insertAt _),map_add (Wall.act a),
      act_single,insert_single,insert_single,act_single]

lemma insert_gr (e : l j = 0) (u : x ∈ graded (shape G) h n) :
    insertAt j x ∈ graded (shape G) (ht h l) n := by
  apply column_mem
  intro i hi
  obtain ⟨w,c⟩ := degree_entry u i hi
  rw [insert_single]
  exact single_degree _ _ (by simp only [ht,e,Nat.add_zero,Nat.add_sub_of_le w]) c

lemma insert_low (e : l j = 0) (u : x ∈ low (Normal G) h n) :
    insertAt j x ∈ low (Normal G) (ht h l) n := by
  apply column_mem
  intro i hi
  rw [insert_single]
  exact single_low _ (by simpa only [ht,e,Nat.add_zero] using low_iff.mp u i hi)

lemma insert_old (j : J) (u : x ∈ low (Normal G) h n) :
    insertAt j x ∈ low (Normal G) (old h) n := by
  apply column_mem
  intro i hi
  rw [insert_single]
  exact single_low _ (low_iff.mp u i hi)

def Keeps (j : J) (X : Matrix (shape G) h) (g : I × J → Col (I × J) G) :=
  ∀ i, g (i,j) = insertAt j (X.row i)

lemma Keeps.commutes (a : Keeps j X g) (e : l j = 0) (x : Col I G) :
    run h l g (insertAt j x) = insertAt j (X.d x) := by
  apply column_eq ((run h l g).comp (insertAt j)) ((insertAt j).comp X.d)
  intro i _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,insert_single,
    run,total_single,Matrix.d,total_single,map_add,insert_act,insert_single,a i]
  simp only [ht,e,Nat.add_zero]

lemma Keeps.cycle (a : Keeps j X g) (e : l j = 0) (i : I) :
    run h l g (g (i,j)) = 0 := by
  rw [a i,a.commutes e,show X.d (X.row i)=0 from X.flat _,map_zero]

end HaefligerThurston.Wall.Tuples.Bridge
