import PathsAlphabet
import CutCost

/-! Restrict an occurrence estimate on a column to its homogeneous
terms, without increasing the number of occurrences. -/
noncomputable section
namespace HaefligerThurston.Homogeneous
open Wall Paths Refinement Refinement.Tuples Finsupp
variable {A M N I J B : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {W : Left L M} {U : Left L N} {p : ℕ}
variable {h : I → ℕ} {n k r : ℕ} (E : Alphabet L B)
open scoped Classical

def choose (m : ℕ) : A →+ A :=
  E.lift (fun b => if E.degree b=m then E.atom b else 0)

lemma choose_grade {z : A} (a : z ∈ L.grade k) (m : ℕ) :
    choose E m z = if k=m then z else 0 := by
  by_cases e : k=m
  · rw [ite_eq_left e]
    apply eq_of_span (g:=AddMonoidHom.id _) _ (E.span k a)
    rintro _ ⟨b,d,rfl⟩
    rw [choose,E.lift_atom,ite_eq_left (d.trans e)];rfl
  · rw [ite_eq_right e]
    apply AddMonoidHom.mem_ker.mp
    apply map_of_span (f:=AddMonoidHom.id _) _ (E.span k a)
    rintro _ ⟨b,d,rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    rw [AddMonoidHom.id_apply,choose,E.lift_atom,ite_eq_right (d ▸ e)]

def sieve (h : I → ℕ) (n r : ℕ) : (I →₀ A) →+ (I →₀ A) :=
  diag (fun i => if h i≤n ∧ h i<r then choose E (n-h i) else 0)

lemma fixed {x : I →₀ A} (a : x ∈ graded L h n) (t : x ∈ low A h r) :
    sieve E h n r x = x := by
  apply Finsupp.ext
  intro i
  rw [sieve,diag_coeff]
  by_cases hi : i∈x.support
  · obtain ⟨w,e⟩ := degree_entry a i hi
    rw [ite_eq_left ⟨w,low_iff.mp t i hi⟩,choose_grade E e,ite_eq_left rfl]
  rw [notMem_support_iff.mp hi,map_zero]

include E in
lemma exact_terms {P : I → ℕ → A → Prop} {x : I →₀ A}
    (g : ∀ i d z, P i d z → z ∈ L.grade d)
    (a : x ∈ graded L h n) (t : x ∈ low A h r)
    (b : Terms (fun y => ∃ i d z, P i d z ∧ y=single i z) k x) :
    Terms (Cut.entry h (fun i d z => h i<r ∧ P i d z) n) k x := by
  rw [←fixed E a t,←mul_one k]
  apply b.map
  rintro _ ⟨i,d,z,w,rfl⟩
  rw [sieve,diag_single]
  split
  · rename_i e
    rw [choose_grade E (g i d z w)]
    split
    · exact Terms.single ⟨i,d,z,by omega,⟨e.2,w⟩,rfl⟩
    · rw [single_zero];exact Terms.empty
  · rw [AddMonoidHom.zero_apply,single_zero];exact Terms.empty

end HaefligerThurston.Homogeneous
