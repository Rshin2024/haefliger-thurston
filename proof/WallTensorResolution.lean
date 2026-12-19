import WallTensorDegree

/-! Applying the coefficient retraction gives a contraction on all
columns, also outside the signed shuffle image. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Tensor
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {F G I J : Type} [Monoid F] [Monoid G] {n m k p : ℕ}
    {V : Type} [AddCommGroup V] {h : I → ℕ} {l : J → ℕ}


variable {x : Col I F} {y : Col J G} {a : Normal F} {b : Normal G}

variable {X : Matrix (shape F) h} {Y : Matrix (shape G) l} {s : Mark X} {t : Mark Y}
    (A : Contraction s) (B : Contraction t)

open SplitColumns

def stopData (X : Matrix (shape F) h) (Y : Matrix (shape G) l) :=
  move _ (proj F G) (matrix X Y) (sub_stable X Y)

lemma ends (X : Matrix (shape F) h) (Y : Matrix (shape G) l) :
    (stopData X Y).Stops := stops _ _ _ (sub_stable X Y)

def extendH := Retreat.carry (ends X Y) (onImage A B)

lemma extendH_grade {z : Col (I × J) (F × G)}
    (u : z ∈ graded (shape (F × G)) (ht h l) n) :
    extendH A B z ∈ graded (shape (F × G)) (ht h l) (n+1) := by
  have e := stop_grade _ _ _ (sub_stable X Y) u
  rw [extendH,Retreat.carry_apply,Retreat.homotopy_eq _ e,Retreat.retract_eq _ e]
  exact AddSubgroup.add_mem _ (walk_up _ _ _ (sub_stable X Y) u _)
    (on_grade A B (step_up _ _ _ (sub_stable X Y) u _))

lemma extendH_base : extendH A B (mark s t).base = 0 := by
  have e : (mark s t).base ∈ (stopData X Y).J := by
    rw [mark_base]
    exact merge_image l s.base t.base
  rw [extendH,Retreat.carry_apply,Retreat.zero_on _ e,Retreat.fixes _ e,on_base,zero_add]

def zeroZ : Differential ℤ := ⟨0,fun _ => rfl⟩

def augmentation (s : Mark X) : Comparison (SplitColumns.complex h X) zeroZ where
  f := s.eps
  commute x := (s.eps_d x).symm

lemma no_eps (s : Mark X) (P : Projector F) (x : Col I F) :
    s.eps (vertical P h x) = 0 := by
  rw [Mark.eps,weight_val,v_entry,s.low0,sign_zero]
  generalize x s.at0 = a
  induction a using normal_induction with
  | zero => simp
  | neg _ ih => rw [map_neg,map_neg,ih,neg_zero]
  | add _ _ ih ik => rw [map_add,map_add,ih,ik,add_zero]
  | init y ys => exact (shape F).positive (P.K_degree (gen_degree y ys))

theorem extendH_contract (z : Col (I × J) (F × G)) :
    (matrix X Y).d (extendH A B z) + extendH A B ((matrix X Y).d z) =
      z - (mark s t).eps z • (mark s t).base :=
  Retreat.carry_aug (ends X Y) (π:=augmentation (mark s t)) (e:=fun r => r • (mark s t).base)
    (no_eps (mark s t) (proj F G)) (h:=onImage A B) (fun _ v => on_sub A B v) z

def contraction : Contraction (mark s t) where
  H := extendH A B
  degree := extendH_grade A B
  base := extendH_base A B
  contraction := extendH_contract A B

end HaefligerThurston.Wall.Tuples.Tensor
