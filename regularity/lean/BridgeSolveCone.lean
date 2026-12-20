import BridgeAugmented

/-! Solve exactly the two equations in the comparison cone, using the
same old bound on input and output. The new component may be zero
when the input is supported in the old summand. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

variable {w : Col (I × Option J) G}


lemma target_old (e : z ∈ low (Normal G) (old h) r) :
    target h z ∈ low (Normal G) (old h) r := by
  apply column_mem
  rintro ⟨i,j⟩ u
  rw [target_single]
  exact sign_mem _ (single_low _ (show old h (i,some j)<r from low_iff.mp e _ u))

variable (X : Matrix (shape G) h) {a : Mark Y} (A : Contraction a)

theorem cone_fill (a' : z ∈ graded (shape G) (ht h l) n)
    (b : x ∈ graded (shape G) h (n+1))
    (z' : z ∈ low (Normal G) (old h) r) (x' : x ∈ low (Normal G) h r)
    (c : (change X A).matrix.d z = 0) (d : (change X A).compare z = X.d x) :
    ∃ u v, u ∈ graded (shape G) (ht h l) (n+1) ∧
    v ∈ graded (shape G) h (n+2) ∧ u ∈ low (Normal G) (old h) r ∧
    v ∈ low (Normal G) h r ∧ (change X A).matrix.d u = z ∧
    (change X A).compare u - X.d v = x := by
  let E := change X A
  let q := prior J x - target h z
  have s : q ∈ graded (shape G) (ht h (rank l)) (n+1) :=
    AddSubgroup.sub_mem _ (prior_grade _ b) (target_grade a')
  have t : q ∈ low (Normal G) (old h) r := AddSubgroup.sub_mem _ (insert_old _ x') (target_old z')
  have e : E.bulk.d q = 0 := by
    have f : E.newD z = 0 := (E.matrix_d z).symm.trans c
    unfold q
    rw [map_sub,E.keep,E.formula,
      f,map_zero,sub_zero,show E.compare z = X.d x from d,sub_self]
  let W := localData A
  let w := W.primitive X (j:=none) rfl r q
  have v : w ∈ graded (shape G) (ht h (rank l)) (n+2) := W.primitive_gr X rfl s _
  have o : w ∈ low (Normal G) (old h) r := W.primitive_old X rfl t _
  have u : E.bulk.d w = q := W.solution X rfl s t e
  rw [E.recovery] at u
  refine ⟨forth h w,-back w,forth_grade v,AddSubgroup.neg_mem _ (back_grade v),
    forth_old o, AddSubgroup.neg_mem _ (back_old o),?_,?_⟩
  · have p := congrArg (forth h) u
    simp only [map_sub,new_new,new_old,q,zero_sub,neg_inj] at p
    exact (E.matrix_d _).trans p
  · have p := congrArg (back (I:=I) (J:=J)) u
    simp only [map_sub,old_old,old_new,q,sub_zero] at p
    rw [map_neg,sub_neg_eq_add,add_comm]
    exact p

end HaefligerThurston.Wall.Tuples.Bridge
