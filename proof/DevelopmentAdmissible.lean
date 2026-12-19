import DevelopmentRecord

/-! The subgroup spanned by all finite plots compatible with the
reserved seams. Degree is allowed to vary in this definition. -/
noncomputable section
namespace HaefligerThurston.Development.Finite
open Smooth Fourier Fourier.Vertical AffinePlot
open Refinement Refinement.Tuples
open scoped Classical Diagram
open Placement.Linear.Model
variable {ι I J : Type} [Fintype ι] {n m r : ℕ}
    {X Y : Stage ι I} {Z : Stage ι J}
    {a : ThinArray.Weight I} {x : FinPlot ι n}
    {α β : ι → ℝ} (L : Space ι ≃L[ℝ] Space ι)

def admissible (X : Stage ι I) : AddSubgroup (space ι).A :=
  AddSubgroup.closure {z | ∃ n, ∃ x : FinPlot ι n, Fits X x ∧ z = gen (M:=space ι) x}

lemma allowed (h : Fits X x) : gen (M:=space ι) x ∈ admissible X :=
  AddSubgroup.subset_closure ⟨_,_,h,rfl⟩

lemma simplex_mem (h : Fits X x) (v : Raw (Fin (n+1))) :
    Placement.Linear.Model.simplex (M:=space ι) x v ∈ admissible X := by
  induction v using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero];exact AddSubgroup.zero_mem _
  | neg _ g => rw [map_neg];exact AddSubgroup.neg_mem _ g
  | add _ _ f g => rw [map_add];exact AddSubgroup.add_mem _ f g
  | of l =>
    change Placement.Linear.Model.simplex (M:=space ι) x (word l) ∈ _
    cases l with
    | nil =>
      rw [Placement.Linear.Model.simplex,Placement.Linear.draw_empty]
      exact AddSubgroup.zero_mem _
    | cons i t =>
      obtain ⟨w,e⟩ := Gauge.list_of_length (show (i::t).length=t.length+1 from rfl)
      rw [e,simplex_vector]
      exact allowed (h.pull (corner ∘ w))

lemma admissible_d {z : (space ι).A} (h : z ∈ admissible X) :
    (space ι).d z ∈ admissible X := by
  apply map_of_span _ h
  rintro _ ⟨n,x,hx,rfl⟩
  rw [←simplex_id (M:=space ι) x,simplex_d]
  exact simplex_mem hx _

lemma admissible_project {z : (space ι).A} (h : z ∈ admissible X) :
    _root_.HaefligerThurston.Vertical.project (space ι) z ∈ admissible X := by
  apply map_of_span _ h
  rintro _ ⟨n,x,hx,rfl⟩
  rw [←simplex_id (M:=space ι) x,_root_.HaefligerThurston.Vertical.project_simplex]
  exact simplex_mem hx _

variable [Nonempty ι] [DecidableEq ι]
theorem signed_mem {z : I → (space ι).A} (h : z ∈ (X.signedSlots a).Q.chain n) (i : I) :
    z i ∈ admissible X := by
  obtain ⟨v,hv,rfl⟩ := h
  have g := (_root_.HaefligerThurston.Vertical.normalized (X.full a).tests).small n hv
  change ((X.full a).atSlot i).linear v ∈ _
  apply map_of_span _ ((X.modelOf a).grade_le n g)
  rintro _ ⟨x,rfl⟩
  rw [Map.linear_gen]
  exact allowed (x.allowed i)

end HaefligerThurston.Development.Finite
