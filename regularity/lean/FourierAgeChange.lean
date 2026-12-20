import FourierAgeStages
/-!
# Charges descend to both components of a changed basis
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Age
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Bridge.Scale
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative

variable {G I J : Type} [Group G] {R : Scale G} {D k l₀ n m p r v : ℕ}
  {s t i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {x : Col I G} {y : Col J G} {w : Col (I × J) G} {a : G} {U : Set G}
  {S : Tags I} {V : Tags J} {τ : I → Bool} {η : J → Bool}
  {X : Matrix (shape G) h} {Y : Matrix (shape G) l} {W : Acyclic Y}
  {g : I × J → Col (I × J) G} {u : Pin (I × J) G}

namespace Rule
variable {B : Rule R I D}

lemma old_part {w : Col (I × Option J) G} (u : w ∈ B.allowed Prod.fst s k) :
    back w ∈ B.allowed id s k := by
  apply pin_mem
  rintro ⟨⟨i,_|j⟩,v⟩ e
  · rw [atomOf,back_none]
    exact full_single (fun _ => full_mem u e)
  · rw [atomOf,back_some]
    exact AddSubgroup.zero_mem _

lemma new_part {w : Col (I × Option J) G} (u : w ∈ B.allowed Prod.fst s k) :
    forth h w ∈ B.allowed Prod.fst s k := by
  apply pin_mem
  rintro ⟨⟨i,_|j⟩,v⟩ e
  · rw [atomOf,forth_none]
    exact AddSubgroup.zero_mem _
  · rw [atomOf,forth_some]
    exact sign_mem _ (full_single (fun _ => full_mem u e))

lemma lift_part (u : w ∈ B.allowed Prod.fst s k) :
    target h w ∈ B.allowed Prod.fst s k := by
  apply pin_mem
  rintro ⟨⟨i,j⟩,v⟩ e
  rw [atomOf,target_single]
  exact sign_mem _ (full_single (fun _ => full_mem u e))

variable {b' : Mark Y} {A : Contraction b'}
    (localA : R.Local A V p) (hasRoom : R.Room p)
    (oldRows : R.Rows S h (fun _ => false) X.row p 0)
    (oldPay : B.Rows id S h X.row p 0)

include localA hasRoom oldRows oldPay

theorem changed {u : I × J} (v : ht h l u < p) (a : (joint S V).ok k u)
    (d : k+expense p≤D) :
    (change X A).compare (node G u) ∈ B.allowed id u.1 (k+expense p) ∧
    (change X A).matrix.row u ∈ B.allowed Prod.fst u.1 (k+expense p) := by
  obtain ⟨i,j⟩ := u
  have b : (joint S (united V)).ok k (i,some j) := ⟨a.1,a.2⟩
  have e : ht h (rank l) (i,some j) ≤ p := by dsimp [ht,rank] at v ⊢;omega
  have c := charged_bulk localA hasRoom oldRows oldPay k _ e b d
  have t : (change X A).bulk.d (target h (node G (i,j))) ∈
      B.allowed Prod.fst i (k+expense p) := by
    rw [node,target_single,sign_natural,Matrix.d,total_basis]
    exact sign_mem _ c
  rw [Extension.compare_val,←node_d (change X A).matrix,Extension.matrix_d,Extension.newD_val]
  exact ⟨old_part t,AddSubgroup.neg_mem _ (new_part t)⟩

theorem field (u : R.After S V h l k n w) (v : n<p)
    (c : w ∈ B.allowed Prod.fst s k) (d : k+expense p+3≤D) :
    (change X A).compare w ∈ B.allowed id s (k+expense p+3) ∧
    (change X A).matrix.d w ∈ B.allowed Prod.fst s (k+expense p+3) := by
  have t := (charged_bulk localA hasRoom oldRows oldPay).differential (into_new u)
    (lift_part c) v d
  rw [Extension.compare_val,Extension.matrix_d,Extension.newD_val]
  exact ⟨old_part t,AddSubgroup.neg_mem _ (new_part t)⟩

end Rule
end HaefligerThurston.Fourier.Tower.Age
