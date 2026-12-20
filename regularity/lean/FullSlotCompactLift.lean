import FullSlotPartition

/-!
# Projecting and lifting chains with a narrower cofinite observation
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Full
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set Filter FreeAbelianGroup Assembly
open ThinArray.Slit (Included into)

variable {M : Model} {A : Action M} {I E B J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m p : ℕ} (D : Full I E B J A) {T S : Test A}

def Subtest (T S : Test A) := ∀ {k}, ∀ x : M.obj k, T.active.fits x → S.active.fits x

def compactProject (T : Test A) : ChainMap (D.restrict T).source.C T.source.C where
  f := D.project.linear
  grade _ _ h := (D.restrict T).map_source _ _ (fun _ e => e.1) h
  commute _ _ _ := D.project.commute _

lemma kernel_scalar {z : D.model.A} (h : z ∈ D.model.grade n)
    (e : D.project.linear z = 0) : ∃ s : Finset I, (D.clear s).linear z = 0 := by
  let v : Col Unit D.model := FreeAbelianGroup.lift (fun _ => z)
  have q (i) : v (of i) = z := lift_apply_of _ _
  have hv (w) : v w ∈ D.model.grade n :=
    on_columns (z:=v) (D:=D.model.grade n) (fun i => by rw [q];exact h) w
  have he : D.project.linear.comp v = 0 := by
    apply FreeAbelianGroup.lift_ext
    intro i
    rw [AddMonoidHom.comp_apply,q,AddMonoidHom.zero_apply,e]
  obtain ⟨s,hs⟩ := D.kernel hv he
  have g := DFunLike.congr_fun hs (of ())
  rw [AddMonoidHom.comp_apply,q,AddMonoidHom.zero_apply] at g
  exact ⟨s,g⟩

lemma narrow_rep (e : Subtest T D.tail.compact) (x : M.obj n) (h : T.active.fits x) :
    ∃ y, (D.restrict T).active.fits y ∧ D.project.f y = x := by
  obtain ⟨y,hy,rfl⟩ := D.active_rep x (e x h)
  exact ⟨y,⟨h,hy.2⟩,rfl⟩

lemma compact_lift (e : Subtest T D.tail.compact) {z : M.A} (h : z ∈ T.source.fit n) :
    ∃ v ∈ (D.restrict T).source.fit n, D.project.linear v = z := by
  have k : T.source.fit n ≤ ((D.restrict T).source.fit n).map D.project.linear := by
    rw [T.source_span]
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,rfl⟩ := D.narrow_rep e _ hx
    exact ⟨_,(D.restrict T).source_red hy,D.project.linear_red _⟩
  exact k h

lemma compact_cycle_lift (e : Subtest T D.tail.compact) {z : M.A}
    (h : z ∈ T.source.C.cycles n) :
    ∃ v ∈ (D.restrict T).source.C.cycles n, D.project.linear v = z := by
  obtain ⟨u,hu,rfl⟩ := D.compact_lift e h.1
  cases n with
  | zero =>
    refine ⟨u,⟨hu,?_⟩,rfl⟩
    exact d_bottom (D.model.grade_le _ hu.1)
  | succ n =>
    have he : D.project.linear (D.model.d u) = 0 := D.project.commute u |>.symm.trans h.2
    obtain ⟨s,hs⟩ := D.kernel_scalar (d_grade hu.1) he
    exact ⟨_,⟨(D.clearCompact T s).grade _ _ hu,((D.clear s).commute u).trans hs⟩,
      D.project_clear _ u⟩

end HaefligerThurston.FiniteSlot.Full
