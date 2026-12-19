import FiniteSlotAxes

/-!
# The first summand of a one-gap kernel

The ordinary partial contraction on the inner factor is compatible
with every observation that tests the inner label exactly. The
mixed primitive has zero outer projection.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Product
open Placement.Linear Placement.Linear.Model Refinement
open Assembly

variable {M N L : Model} {A : Action M} {C : Action N} {n p : ℕ}
  (F : Product M N L) {z : L.A}

lemma fill_kernel (A : Action M) {R : Test C} (h : z ∈ F.ker (Test.exactly A) R n) :
    F.fill z ∈ F.ker (Test.exactly A) R (n+1) := by
  apply (F.ker_iff _ _).mpr
  refine ⟨F.fill_grade (F.ker_block h),?_⟩
  change (F.observe (Test.exactly A) R).linear (F.sweep M.primitive z) = 0
  rw [F.sweep_eq,map_add,((F.ker_iff _ _).mp (F.diag_kernel _ _ h)).2,add_zero]
  apply eq_of_span (f:=(F.observe (Test.exactly A) R).linear.comp (F.fix M.primitive)) (g:=0) _ h
  rintro _ ⟨x,y,e,rfl⟩
  have e₁ : F.first.f x = F.first.f y := e.1
  have e₂ := (R.project_eq _ _).mp e.2
  rw [AddMonoidHom.comp_apply,map_sub,F.fix_gen,F.fix_gen,map_sub,
    Relative.correction,Relative.correction,F.observe_run,F.observe_run,e₁,e₂,sub_self,
    AddMonoidHom.zero_apply]

lemma fill_blind (A : Action M) (R : Test C) (h : z ∈ L.block n) :
    F.fill z ∈ F.ker (Test.blind A) R (n+1) := by
  apply F.blind A (L.grade_le _ (F.fill_grade h))
  rw [(F.fill_sides z).2]
  exact AddSubgroup.zero_mem _

lemma axis₁_blind (A : Action M) (R : Test C) {x : M.A} (h : x ∈ M.grade n) :
    F.axis₁.linear x ∈ F.ker (Test.blind A) R n := by
  apply F.blind A (L.grade_le _ (F.axis₁.grade h))
  rw [F.axis₁_second h]
  exact AddSubgroup.zero_mem _

lemma fill_axis₁ (low : Basis.AcyclicBelow M.complex p) (hn : n < p)
    (h : z ∈ L.grade n) (hd : L.d z = 0) :
    L.d (F.axis₁.linear (M.primitive (F.first.linear z))) = F.axis₁.linear (F.first.linear z) := by
  have e := F.first.grade h
  have g := primitive_eq low hn (M.grade_le _ e)
  rw [F.first.commute,hd,map_zero,map_zero,add_zero,clean_grade e] at g
  rw [F.axis₁.commute]
  exact congrArg F.axis₁.linear g

end HaefligerThurston.FiniteSlot.Product
