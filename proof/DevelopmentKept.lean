import DevelopmentOrbit

/-! The subgroup used to reflect the square identity from a common
chart. This is only an auxiliary test on individual slots. -/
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

variable {L} {R : Space ι ≃L[ℝ] Space ι} {u : Actor a X Y r} {i : I}
  {g : Point r → Equiv.Perm (Space ι)}
open Diagram (trace)

open HaefligerThurston.Vertical

def kept (X : Stage ι I) :=
  admissible X ⊓ (project (space ι) - AddMonoidHom.id (space ι).A).ker

lemma kept_iff {z : (space ι).A} :
    z ∈ kept X ↔ z ∈ admissible X ∧ project (space ι) z = z :=
  ⟨fun e => ⟨e.1,sub_eq_zero.mp e.2⟩,fun e => ⟨e.1,sub_eq_zero.mpr e.2⟩⟩

lemma kept_d {z : (space ι).A} (h : z ∈ kept X) : (space ι).d z ∈ kept X := by
  obtain ⟨e,t⟩ := kept_iff.mp h
  exact kept_iff.mpr ⟨admissible_d e,
    (Vertical.commute _ _).symm.trans (congrArg _ t)⟩

variable [Nonempty ι]

lemma kept_fire (u : Actor a X Y r) (i : I) {z : (space ι).A} (h : z ∈ admissible X) :
    Shift.fire u i z ∈ kept Y := by
  apply map_of_span _ h
  rintro _ ⟨n,x,e,rfl⟩
  rw [Shift.fire_gen _ _ e,Shift.terms]
  apply Placement.Linear.draw_span _ _ (Shift.steps_mem r n)
  intro v
  apply kept_iff.mpr
  exact ⟨admissible_project (allowed (u.fits i e _ _)),idem _ _⟩

variable [DecidableEq ι]

theorem signed_kept {z : I → (space ι).A} (h : z ∈ (X.signedSlots a).Q.chain n) (i : I) :
    z i ∈ kept X := kept_iff.mpr ⟨signed_mem h i,Receipt.fixed h i⟩

end HaefligerThurston.Development.Finite
