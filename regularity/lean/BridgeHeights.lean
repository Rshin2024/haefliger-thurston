import BridgeSeparate

/-! Height, total degree, and filtration under suspension. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

variable {w : Col (I × Option J) G}


lemma prior_grade (l : J → ℕ) (e : x ∈ graded (shape G) h n) :
    prior J x ∈ graded (shape G) (ht h (rank l)) n :=
  insert_gr (show rank l none=0 from rfl) e

lemma target_grade (e : z ∈ graded (shape G) (ht h l) n) :
    target h z ∈ graded (shape G) (ht h (rank l)) (n+1) := by
  apply column_mem
  rintro ⟨i,j⟩ u
  obtain ⟨a,b⟩ := degree_entry e _ u
  rw [target_single]
  exact sign_mem _ (single_degree _ _ (by dsimp [ht,rank] at a ⊢;omega) b)

lemma back_grade (e : w ∈ graded (shape G) (ht h (rank l)) n) :
    back w ∈ graded (shape G) h n := by
  apply column_mem
  rintro ⟨i,_|j⟩ u
  · obtain ⟨a,b⟩ := degree_entry e _ u
    rw [back_none]
    exact single_degree _ _ (by dsimp [ht,rank] at a ⊢;omega) b
  · rw [back_some];exact AddSubgroup.zero_mem _

lemma forth_grade (e : w ∈ graded (shape G) (ht h (rank l)) n) :
    forth h w ∈ graded (shape G) (ht h l) (n-1) := by
  apply column_mem
  rintro ⟨i,_|j⟩ u
  · rw [forth_none];exact AddSubgroup.zero_mem _
  · obtain ⟨a,b⟩ := degree_entry e _ u
    rw [forth_some]
    exact sign_mem _ (single_degree _ _ (by dsimp [ht,rank] at a ⊢;omega) b)

lemma forth_low (e : w ∈ low (Normal G) (ht h (rank l)) (n+1)) :
    forth h w ∈ low (Normal G) (ht h l) n := by
  apply column_mem
  rintro ⟨i,_|j⟩ u
  · rw [forth_none];exact AddSubgroup.zero_mem _
  · have a := low_iff.mp e _ u
    rw [forth_some]
    exact sign_mem _ (single_low _ (by dsimp [ht,rank] at a ⊢;omega))

lemma back_old (e : w ∈ low (Normal G) (old h) n) :
    back w ∈ low (Normal G) h n := by
  apply column_mem
  rintro ⟨i,_|j⟩ u
  · rw [back_none]
    exact single_low _ (show h i<n from low_iff.mp e _ u)
  · rw [back_some];exact AddSubgroup.zero_mem _

lemma forth_old (e : w ∈ low (Normal G) (old h) n) :
    forth h w ∈ low (Normal G) (old h) n := by
  apply column_mem
  rintro ⟨i,_|j⟩ u
  · rw [forth_none];exact AddSubgroup.zero_mem _
  · rw [forth_some]
    exact sign_mem _ (single_low _ (show old h (i,j)<n from low_iff.mp e _ u))

end HaefligerThurston.Wall.Tuples.Bridge
