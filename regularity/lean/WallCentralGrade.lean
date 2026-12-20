import WallCentralDecay

/-! A test on homogeneous pure tensors suffices for a whole graded
chain in the image. Neither factor is required to be a cycle. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {Z B G I J : Type} [Monoid Z] [Monoid B] [Monoid G]
    {h : I → ℕ} {l : J → ℕ} {n m k p r q : ℕ}

namespace Coords
variable (C : Coords Z B G) {X : Matrix (shape Z) h} {s : Mark X}
    {A : Contraction s} {x : Col I Z} {y : Normal B} {z : Col I G}
open SplitColumns
variable {V : Type} [AddCommGroup V]

lemma graded_cuts {f : Col I Z →+ Normal B →+ V} {W : AddSubgroup V}
    (a : z ∈ graded (shape G) h n)
    (g : ∀ k m, k+m=n → ∀ x ∈ graded (shape Z) h k, ∀ y ∈ level B m, f x y ∈ W) :
    C.applyCuts f z ∈ W := by
  apply column_mem
  intro i hi
  obtain ⟨l,v⟩ := degree_entry a i hi
  rw [cuts_one]
  apply map_of_span _ (induced_level C.split v)
  rintro _ ⟨t,p,_,rfl⟩
  rw [aw_simplex]
  apply cut_control _ _ p (S:=Set.univ) (T:=Set.univ) (fun _ _ => ⟨trivial,trivial⟩)
  intro k m e x hx y hy
  exact g (h i+k) m (by omega) _ (single_degree _ _ rfl hx) _ hy

lemma cuts_image (h : I → ℕ) (w : z ∈ image C.project I) : C.applyCuts C.stack z = z := by
  apply sub_eq_zero.mp
  change z ∈ (C.applyCuts (I:=I) C.stack - AddMonoidHom.id _).ker
  apply C.generates h _ w
  intro k x _ y
  exact sub_eq_zero.mpr (C.cuts_stack C.stack x y)

lemma image_grade {W : AddSubgroup (Col I G)}
    (a : z ∈ graded (shape G) h n) (u : z ∈ image C.project I)
    (g : ∀ k m, k+m=n → ∀ x ∈ graded (shape Z) h k, ∀ y ∈ level B m, C.stack x y ∈ W) :
    z ∈ W := by
  rw [←C.cuts_image h u]
  exact C.graded_cuts a g

lemma h0_grade (A : Contraction s) (a : z ∈ graded (shape G) h n) :
    C.h0 A z ∈ graded (shape G) h (n+1) := by
  apply C.graded_cuts a
  intro k m e x w y b
  apply map_of_span _ b
  rintro _ ⟨t,r,_,rfl⟩
  cases t with
  | nil => simp at r
  | cons o os =>
    rw [fiber,withHead_value,AddMonoidHom.comp_apply,show n+1=k+1+m by omega]
    exact C.stack_grade (C.local_degree A o w) (simplex_grade r)

lemma h0_image (A : Contraction s) (a : z ∈ graded (shape G) h n) :
    C.h0 A z ∈ image C.project I := by
  apply C.graded_cuts a
  intro k m e x w y b
  apply map_of_span _ b
  rintro _ ⟨t,r,_,rfl⟩
  cases t with
  | nil => simp at r
  | cons o os =>
    rw [fiber,withHead_value,AddMonoidHom.comp_apply]
    exact C.projected_stack _ _

lemma h0_zero (A : Contraction s) (a : z ∈ graded (shape G) h n) :
    C.ontoBase s (C.h0 A z) = 0 := by
  apply AddMonoidHom.mem_ker.mp
  apply C.graded_cuts a
  intro k m e x w y b
  apply map_of_span _ b
  rintro _ ⟨t,r,_,rfl⟩
  cases t with
  | nil => simp at r
  | cons o os =>
    apply AddMonoidHom.mem_ker.mpr
    rw [fiber,withHead_value,AddMonoidHom.comp_apply,onto_stack,s.eps_positive (C.local_degree A o w),
      zero_smul]

end Coords
end HaefligerThurston.Wall.Tuples
