import FiniteSlotCoreInclusion

/-!
# Retraction to compact inner columns on the gapped subcomplex
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.System
open Set Assembly
open Placement.Linear (Model)
open Placement.Linear.Model Refinement FreeAbelianGroup
open ThinArray.Slit (Included into)

variable {M : Model} {A : Action M} {E J W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set E} {n : ℕ} (D : System A E J) (H : J → AddSubgroup (FreeAbelianGroup W))
  (F : Exterior U) (hu : IsOpen U)

include hu in
lemma write_axis (x : Col W (Interior.space U)) :
    writeGap F ((F.product hu M).axis₁.linear.comp x) = (push W (anchor M U)).f x := by
  apply AddMonoidHom.ext
  intro w
  apply on_gen (f:=(F.gapped.embed M).linear.comp (F.product hu M).axis₁.linear)
    (g:=(anchor M U).linear) (x w)
  intro k y
  rw [AddMonoidHom.comp_apply,Map.linear_gen,Map.linear_gen,Map.linear_gen]
  apply congrArg (gen (M:=slots E M))
  exact Prod.ext (Plot.ext (fun _ => mul_one _)) rfl

def projection (z : Col W (slots E M)) :=
  (F.product hu M).first.linear.comp (readGap F z)

lemma project_write (v : Col W (both F.gapped.model M)) :
    projection F hu (writeGap F v) = (F.product hu M).first.linear.comp v := by
  apply AddMonoidHom.ext
  intro w
  exact congrArg (F.product hu M).first.linear (F.gapped.left_inverse (v w))

lemma project_anchor (x : Col W (Interior.space U)) :
    projection F hu ((push W (anchor M U)).f x) = x := by
  rw [← write_axis F hu,project_write]
  exact AddMonoidHom.ext (fun w => (F.product hu M).axis₁_first (x w))

omit [FiniteDimensional ℝ E] in
lemma write_inj : Function.Injective (writeGap (M:=M) (W:=W) F) :=
  push_injective W (F.gapped.injective M)

lemma project_d {z : Col W (slots E M)} (hz : z ∈ (D.position H F.toSector U).fit (n+1)) :
    (Interior.space U).d.comp (projection F hu z) = projection F hu ((slots E M).d.comp z) := by
  have e : readGap F ((slots E M).d.comp z) = (both F.gapped.model M).d.comp (readGap F z) := by
    apply write_inj F
    rw [D.write_read H F (z:=(slots E M).d.comp z) ((D.position H F.toSector U).down _ _ hz),← write_d,
      D.write_read H F hz]
  rw [projection,projection,e]
  exact AddMonoidHom.ext (fun _ => (F.product hu M).first.commute _)

variable [IsEmpty J]

lemma project_grade {z : Col W (slots E M)} (hz : z ∈ (D.position H F.toSector U).fit n) :
    projection F hu z ∈ (columns W (Interior.space U)).chain n := by
  have h := D.read_split H F hu (fun j => isEmptyElim j) hz
  unfold split at h
  exact fun w => (F.product hu M).first.grade (h.grade w)

include hu in
lemma gap_injective (n : ℕ) : Function.Injective ((into (D.core_gap H F)).map n) := by
  apply ((into (D.core_gap H F)).map_injective_iff _).mpr
  rintro z hz ⟨v,hv,he⟩
  obtain ⟨x,hx,rfl⟩ := hz.1
  change (slots E M).d.comp v = (push W (anchor M U)).f x at he
  have e := D.project_d H F hu hv
  rw [he,project_anchor] at e
  exact into_image_bounds (push W (anchor M U)) ⟨_,D.project_grade H F hu hv,e⟩

end HaefligerThurston.FiniteSlot.System
