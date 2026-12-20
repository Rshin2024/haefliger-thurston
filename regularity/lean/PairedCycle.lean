import PairedExtract

/-! The paired lifting result for the actual free modules. The input is
an integral sum of prescribed pairs. The output cycle and link both
have strictly positive coefficient dimension. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Paired
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

open Bridge

open Coords
open scoped Classical
variable {i : I} {v u : List G} {a b : G}

variable {α : Mark Y} {A : Contraction α} {F : Link I J G} {w : Total I J G}

namespace Net
variable (X : Matrix (shape G) h) (A : Contraction α) (B : Finset (G × G)) (U : Net G)


def couple (U : Net G) (T : Set I) (h : I → ℕ) (n : ℕ) (x : Col I G) :=
  ∃ i ∈ T, ∃ v w, v ≠ [] ∧ h i+v.length=n+1 ∧ last v=1 ∧ last w=1 ∧
    (U.paint T).agree v w ∧ x = atList i v - atList i w

variable {T : Set I}

lemma tuple_datum (a : U.couple T h n x) : x ∈ graded (shape G) h n := by
  obtain ⟨i,_,v,w,_,c,_,_,b,rfl⟩ := a
  have t := (U.paint T).length_eq b
  exact AddSubgroup.sub_mem _ (list_degree _ c) (list_degree _ (by omega))

lemma tuple_reduced (a : U.couple T h n x) : x ∈ low (Normal G) h n := by
  obtain ⟨i,_,v,w,f,c,d,e,b,rfl⟩ := a
  have t := (U.paint T).length_eq b
  by_cases l : v.length = 1
  · obtain ⟨g,rfl⟩ := List.length_eq_one_iff.mp l
    obtain ⟨g',rfl⟩ := List.length_eq_one_iff.mp t.symm
    change g=1 at d
    change g'=1 at e
    rw [d,e,sub_self]
    exact AddSubgroup.zero_mem _
  · have y := List.length_pos_iff.mpr f
    exact AddSubgroup.sub_mem _ (leaf_low (by omega) _) (leaf_low (by omega) _)

lemma input_full (a : Terms (U.couple T h n) m x) :
    x ∈ graded (shape G) h n ∧ x ∈ low (Normal G) h n :=
  ⟨a.mem _ (fun _ => tuple_datum _),a.mem _ (fun _ => tuple_reduced _)⟩

lemma matched_terms (u : Contains X T B) (a : Terms (U.couple T h n) m x) :
    build X A B n U x ∈ low (Normal G) (totalHeight h l) (n+1) := by
  apply Refinement.map_of_span _ (a.mem (AddSubgroup.closure {x | U.couple T h n x})
    (fun _ t => AddSubgroup.subset_closure t))
  rintro _ ⟨i,t,v,w,_,b,c,d,f,rfl⟩
  rw [map_sub]
  exact paired X A B U u n i t v w b c d f

def raised (n : ℕ) (x : Col I G) := forth h (build X A B n U x)
def link (n : ℕ) (x : Col I G) := -back (build X A B n U x)

theorem lift_cycle (u : Contains X T B) (a : Terms (U.couple T h n) m x)
    (e : classes (X.d x) = 0) :
    let y := raised X A B U n x
    let z := link X A B U n x
    y ∈ graded (shape G) (ht h l) n ∧ y ∈ low (Normal G) (ht h l) n ∧
    z ∈ graded (shape G) h (n+1) ∧ z ∈ low (Normal G) h n ∧
    classes ((change X A).matrix.d y) = 0 ∧
    classes ((change X A).compare y) - classes x = classes (X.d z) := by
  have r := holds X A B U n
  obtain ⟨g,t⟩ := input_full U a
  have f := r.degree rfl g
  exact ⟨forth_grade f,forth_low (matched_terms X A B U u a),
    AddSubgroup.neg_mem _ (back_grade f),AddSubgroup.neg_mem _ (back_old (r.filtered rfl g t)),
    cone_results (change X A) (cone_classes X A U B g e)⟩

end Net
end HaefligerThurston.Wall.Tuples.Paired
