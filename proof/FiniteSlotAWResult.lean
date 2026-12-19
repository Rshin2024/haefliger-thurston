import FiniteSlotAWRows

/-!
# The second summand of a one-gap kernel

A marked first factor paired with an arbitrary reduced second factor
requires simultaneous filling only in strictly smaller degrees of
the first. Both coordinate projections of the resulting primitive
vanish. All selected row equations are preserved.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Product
open Placement.Linear (Model)
open Placement.Linear.Model Refinement FreeAbelianGroup

variable {M N L : Model} {A : Action M} {C : Action N} {J W : Type} {n p : ℕ}
  (F : Product M N L) {Q : Equations A J} {z : Col W L}

lemma support_columns [Finite W] (h : ∀ w, z w ∈ L.block n) :
    ∃ B : Faces M, ∀ w, z w ∈ F.support B n := by
  obtain ⟨S,hS,hz⟩ := finite_columns h
  refine ⟨Faces.generated (hS.image F.first.f),fun w => span_mono ?_ (hz w)⟩
  intro x hx
  exact Faces.contains _ ⟨x,hx,rfl⟩

theorem relative_fill [Finite W] (C : Action N)
    (low : ∀ i, 0 < i → i < n+1 → Q.Fills i)
    (H : J → AddSubgroup (FreeAbelianGroup W)) (R : J → Test C)
    (h : ∀ w, z w ∈ F.ker Q.compact (Test.exactly C) (n+1))
    (s : ∀ j, ∀ w ∈ H j, z w ∈ F.ker (Q.sheet j) (R j) (n+1))
    (hd : L.d.comp z = 0) (he : F.first.linear.comp z = 0) :
    ∃ v : Col W L,
      (∀ w, v w ∈ F.ker Q.compact (Test.exactly C) (n+2)) ∧
      (∀ j, ∀ w ∈ H j, v w ∈ F.ker (Q.sheet j) (R j) (n+2)) ∧
      L.d.comp v = z ∧ F.first.linear.comp v = 0 ∧ F.second.linear.comp v = 0 := by
  obtain ⟨B,hB⟩ := F.support_columns (z:=z) (fun w => F.ker_block (h w))
  obtain ⟨P,hp⟩ := Equations.primitive B low
  refine ⟨(F.sweep P).comp z,fun w => F.sweep_kernel C hp (hB w) (h w),
    fun j w hw => F.sweep_sheet hp j (R j) (hB w) (h w) (s j w hw),
    AddMonoidHom.ext (fun w => F.sweep_exact C hp (hB w) (h w)
      (DFunLike.congr_fun hd w) (DFunLike.congr_fun he w)),?_,?_⟩
  · exact AddMonoidHom.ext (fun w => (F.sweep_sides P (z w)).1)
  exact AddMonoidHom.ext (fun w => (F.sweep_sides P (z w)).2)

end HaefligerThurston.FiniteSlot.Product
