import FiniteSlotFrame

/-!
# Projection onto a subset of labels

This is a degreewise projection. It preserves a kernel whenever the
projection test is determined by the corresponding observation. No
commutation with face maps is asserted for this projection.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Refinement.Tuples
open ThinArray.Slit (pairs pairs_grade)

variable {n : ℕ} {M : Model} {P Q : M.obj n → Prop} {z : M.A}
  {R : M.obj n → M.obj n → Prop}

open scoped Classical in
def select (P : M.obj n → Prop) := byDegree (M:=M) (fun x => if P x then gen x else 0)

lemma select_pos {x : M.obj n} (h : P x) : select P (gen x) = gen x := by
  classical
  rw [select,byDegree_gen,ite_eq_left h]

lemma select_neg {x : M.obj n} (h : ¬P x) : select P (gen x) = 0 := by
  classical
  rw [select,byDegree_gen,ite_eq_right h]

lemma select_id (h : z ∈ span M n P) : select P z = z := by
  apply eq_of_span (f:=select P) (g:=AddMonoidHom.id M.A) _ h
  rintro _ ⟨x,hx,rfl⟩
  exact select_pos hx

lemma select_both (Q : M.obj n → Prop) (h : z ∈ span M n P) :
    select Q z ∈ span M n (fun x => P x ∧ Q x) := by
  apply map_of_span _ h
  rintro _ ⟨x,hx,rfl⟩
  by_cases he : Q x
  · rw [select_pos he]
    exact span_gen ⟨hx,he⟩
  rw [select_neg he]
  exact AddSubgroup.zero_mem _

lemma select_mem (Q : M.obj n → Prop) (h : z ∈ M.block n) : select Q z ∈ span M n Q := by
  apply map_of_span _ h
  rintro _ ⟨x,rfl⟩
  by_cases he : Q x
  · rw [select_pos he]
    exact span_gen he
  rw [select_neg he]
  exact AddSubgroup.zero_mem _

lemma select_pairs (e : ∀ x y, R x y → (P x ↔ P y)) (h : z ∈ pairs M n R) :
    select P z ∈ pairs M n R := by
  apply map_of_span _ h
  rintro _ ⟨x,y,hxy,rfl⟩
  rw [map_sub]
  by_cases hx : P x
  · rw [select_pos hx,select_pos ((e _ _ hxy).mp hx)]
    exact pair_gen hxy
  rw [select_neg hx,select_neg (mt (e _ _ hxy).mpr hx),sub_zero]
  exact AddSubgroup.zero_mem _

lemma span_both (h : z ∈ span M n P) (k : z ∈ span M n Q) :
    z ∈ span M n (fun x => P x ∧ Q x) := by
  simpa only [select_id k] using select_both Q h

end HaefligerThurston.FiniteSlot
