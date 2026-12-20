import TransportCore.PlaceComplexMap

/-! Individual unsigned face operators on the ambient group of a plot model. -/
noncomputable section
namespace HTRange
open FiniteOrderTools.Placement.Linear
open Model FiniteOrderTools.Refinement

/-- Delete vertex `i` in degree `q+1`, and vanish on all other degrees. -/
def faceLin (D : Model) (q : ℕ) (i : Fin (q+2)) : D.A →+ D.A :=
  Model.extend (fun k x => if e : k = q+1 then
    gen (D.pull (e ▸ x : D.obj (q+1)) i.succAbove) else 0)

variable {D E : Model} {q : ℕ}

theorem faceLin_gen (i : Fin (q+2)) (x : D.obj (q+1)) :
    faceLin D q i (gen x) = gen (D.pull x i.succAbove) := by
  rw [faceLin, extend_gen, dite_eq_left rfl]

theorem faceLin_gen_ne (i : Fin (q+2)) {k : ℕ} (x : D.obj k) (h : k ≠ q+1) :
    faceLin D q i (gen x) = 0 := by
  rw [faceLin, extend_gen, dite_eq_right h]

theorem faceLin_red (i : Fin (q+2)) (x : D.obj (q+1)) :
    faceLin D q i (red x) = red (D.pull x i.succAbove) := by
  rw [red, map_sub, faceLin_gen, faceLin_gen, D.base_pull, red]

theorem faceLin_grade (i : Fin (q+2)) {x : D.A} (hx : x ∈ D.grade (q+1)) :
    faceLin D q i x ∈ D.grade q := by
  apply map_of_span _ hx
  rintro _ ⟨a, rfl⟩
  rw [faceLin_red]
  exact red_mem _

theorem faceLin_map (F : Model.Map D E) (i : Fin (q+2)) (x : D.A) :
    faceLin E q i (F.linear x) = F.linear (faceLin D q i x) := by
  apply on_gen (f := (faceLin E q i).comp F.linear) (g := F.linear.comp (faceLin D q i))
  intro k a
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, F.linear_gen]
  by_cases h : k = q+1
  · subst k
    rw [faceLin_gen, faceLin_gen, F.linear_gen, F.pull]
  · rw [faceLin_gen_ne i _ h, faceLin_gen_ne i _ h, map_zero]

theorem d_eq_sum_faceLin {x : D.A} (hx : x ∈ D.grade (q+1)) :
    D.d x = ∑ i : Fin (q+2), (-1 : ℤ)^i.val • faceLin D q i x := by
  let δ : D.A →+ D.A := ∑ i : Fin (q+2), (-1 : ℤ)^i.val • faceLin D q i
  have eval (y : D.A) : δ y = ∑ i : Fin (q+2), (-1 : ℤ)^i.val • faceLin D q i y := by
    simp only [δ, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply]
  rw [← eval]
  apply eq_of_span (f := D.d) (g := δ) _ hx
  rintro _ ⟨a, rfl⟩
  simp only [eval, d_red, faceLin_red]

end HTRange
