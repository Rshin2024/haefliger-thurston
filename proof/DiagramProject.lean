import DiagramColors
import PathsGrade

/-! The change from a relation on a free column to an exact
boundary over the vertical coefficient module. -/
noncomputable section
namespace HaefligerThurston.Diagram
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {G H K A B C : Type} [Monoid G] [Monoid H] [Monoid K]
    [Monoid A] [Monoid B] [Monoid C] {π : G →* A} {ρ : H →* B} {σ : K →* C}
    {X Y I J : Type} {n m : ℕ}

open Wall Finsupp
variable {h : I → ℕ} {l : J → ℕ} {y : I →₀ Chains π}

def vertical (π : G →* A) := (Morph.self π).left

def project (π : G →* A) (I : Type) : (I →₀ Chains π) →+ (I →₀ Orbit π) :=
  liftAddHom fun i => (singleAddHom i).comp (orbit π)

lemma project_single (i : I) (a : Chains π) :
    project π I (single i a) = single i (orbit π a) := liftAddHom_apply_single _ _ _

lemma project_apply (x : I →₀ Chains π) (i : I) : project π I x i = orbit π (x i) := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add j a _ _ _ ih =>
    rw [map_add,project_single,add_apply,add_apply,map_add,ih]
    by_cases e : i=j
    · subst j;rw [single_eq_same,single_eq_same]
    · rw [single_eq_of_ne e,single_eq_of_ne e,map_zero]

lemma project_zero (e : y ∈ rel (constantMap π) I) : project π I y = 0 := by
  apply AddMonoidHom.mem_ker.mp
  apply map_of_span (f:=AddMonoidHom.id _) _ e
  rintro _ ⟨g,x,rfl⟩
  apply AddMonoidHom.mem_ker.mpr
  rw [AddMonoidHom.id_apply,map_sub,sub_eq_zero]
  apply Finsupp.ext
  intro i
  change project π I (act (vertex π g) x) i = _
  rw [project_apply,project_apply,act_coeff,orbit_same]

lemma project_grade (e : y ∈ graded (shape π) h n) :
    project π I y ∈ (vertical π).totalGrade h n := by
  intro i
  rw [project_apply,Paths.Left.slot]
  have w := piece_value e i
  unfold part at w
  split
  · rename_i b
    rw [ite_eq_left b] at w
    exact ⟨_,w,rfl⟩
  · rename_i b
    rw [ite_eq_right b,AddSubgroup.mem_bot] at w
    rw [w,map_zero]
    exact AddSubgroup.zero_mem _

lemma project_act (a : Chains π) (x : I →₀ Chains π) :
    project π I (act a x) = (vertical π).attach x (orbit π a) := by
  apply Finsupp.ext
  intro i
  rw [project_apply,act_coeff,Paths.Left.attach_apply,vertical,Morph.act_orbit,Morph.self_apply]

lemma project_chain (U : Matrix (shape π) h) (x : I →₀ Chains π) :
    project π I (U.d x) = (vertical π).run U (project π I x) := by
  apply column_eq ((project π I).comp U.d) (((vertical π).run U).comp (project π I))
  intro i _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Matrix.d,total_single,
    map_add,project_single,project_act,project_single,Paths.Left.run_single,sign_natural]
  rfl

end HaefligerThurston.Diagram
