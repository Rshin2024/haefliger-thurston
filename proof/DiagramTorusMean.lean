import DiagramPoint

/-! A total barycentric operation on the torus agreeing with the
ordinary affine interpolation on every small configuration. -/
noncomputable section
namespace HaefligerThurston.Diagram
open Smooth AffinePlot.Sheets Prefix.Phase
variable {ι X : Type} [Fintype ι] {n : ℕ}
open scoped Classical

namespace Torus

def diff (x y : UnitAddTorus ι) : Space ι :=
  if h : ∃ v : Space ι, project v = x-y ∧ ‖v‖ < 1/2 then h.choose else 0

lemma unique {x y : Space ι} (a : ‖x‖ < 1/2) (b : ‖y‖ < 1/2)
    (e : project x = project y) : x=y := by
  let v : Deck ι := ⟨x-y,period_fiber e⟩
  have t : ‖v.val‖ < 1 := by
    change ‖x-y‖ < 1
    linarith [norm_sub_le x y]
  exact sub_eq_zero.mp (congrArg Subtype.val (short_lattice v t))

omit [Fintype ι] in
lemma project_sub (x y : Space ι) : project (x-y) = project x - project y := by
  funext j
  simp only [project,Pi.sub_apply,PiLp.sub_apply,AddCircle.coe_sub]

lemma diff_small {x y : Space ι} (a : ‖x-y‖ < 1/2) :
    diff (project x) (project y) = x-y := by
  have t : ∃ v : Space ι, project v=project x - project y ∧ ‖v‖ < 1/2 :=
    ⟨_,project_sub x y,a⟩
  rw [diff,dite_eq_left t]
  exact unique t.choose_spec.2 a (t.choose_spec.1.trans (project_sub x y).symm)

def center (t : Bary (UnitAddTorus ι)) :=
  t.site + project (t.average (fun x => diff x t.site))

lemma mean_formula (v : Fin n → Space ι) (w : stdSimplex ℝ (Fin n))
    (a : ∀ i j, ‖v i - v j‖ < 1/2) :
    center (Bary.ofWeights (project ∘ v) w) = project (∑ i, w.val i • v i) := by
  obtain ⟨j,e⟩ := Bary.in_range _ (project ∘ v) w rfl
  rw [center,←e,Bary.average_weights]
  simp only [Function.comp_apply,diff_small (a _ _),smul_sub,
    Finset.sum_sub_distrib,←Finset.sum_smul,w.property.2,one_smul,project_sub]
  abel

lemma center_point (x : UnitAddTorus ι) : center (Bary.atPoint x) = x := by
  obtain ⟨y,rfl⟩ := (project_quotient ι).surjective x
  have t : Bary.atPoint (project y) =
      Bary.ofWeights (project ∘ (fun _ : Fin 1 => y)) (stdSimplex.vertex 0) := by
    apply Bary.ext
    funext f
    simp [Bary.ofWeights,Bary.atPoint,Pi.single_apply]
  rw [t,mean_formula _ _ (by intro i j;simp)]
  simp [Pi.single_apply]

def mean (ι : Type) [Fintype ι] : Mean (UnitAddTorus ι) where
  center := center
  point := center_point

end Torus
end HaefligerThurston.Diagram
