import Range.PFace

/-! Face identities on the reduced integral grades of a one-vertex model. -/
namespace HTRange
open FiniteOrderTools.Placement.Linear

/-- Deleting vertices in either order induces the same map on reduced chains. -/
theorem faceLin_faceLin {D : Model} {k : ℕ} (i j : Fin (k+2)) (h : i ≤ j)
    {x : D.A} (hx : x ∈ D.grade (k+2)) :
    faceLin D k i (faceLin D (k+1) j.succ x) =
      faceLin D k j (faceLin D (k+1) i.castSucc x) := by
  have hcomp : j.succ.succAbove ∘ i.succAbove = i.castSucc.succAbove ∘ j.succAbove := by
    funext a
    simpa only [Function.comp_apply, Fin.succAbove_succ_of_le j i h,
      Fin.predAbove_succ_of_le i j h] using
      (Fin.succAbove_succAbove_succAbove_predAbove j.succ i a).symm
  apply FiniteOrderTools.Refinement.eq_of_span
    (f := (faceLin D k i).comp (faceLin D (k+1) j.succ))
    (g := (faceLin D k j).comp (faceLin D (k+1) i.castSucc)) _ hx
  rintro _ ⟨u, rfl⟩
  simp only [AddMonoidHom.comp_apply, faceLin_red, D.comp, hcomp]

/-- A vertex face vanishes in the reduced complex. -/
theorem faceLin_zero {D : Model} (i : Fin 2) {x : D.A} (hx : x ∈ D.grade 1) :
    faceLin D 0 i x = 0 := by
  have hz := faceLin_grade (D := D) (q := 0) i hx
  rw [D.grade_zero] at hz
  exact AddSubgroup.mem_bot.mp hz

end HTRange
