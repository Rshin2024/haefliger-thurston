import HigherRealNatural
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Projection

/-!
# Simultaneous horizontal lifts without a flatness hypothesis

At degree k choose a rational linear lift of the residual on universal
vacuum generators. Evaluation extends this correction to all inputs and
all targets. Every correction is made at a single homogeneous degree.
-/

noncomputable section
namespace HaefligerThurston.Pinned.Natural
open Module ExteriorAlgebra CE
open scoped TensorProduct

variable {L I H U Y V : Type} [Fintype I] [DecidableEq I]
    [LieRing L] [LieAlgebra ℚ L]
    [AddCommGroup H] [Module ℚ H] [AddCommGroup U] [Module ℚ U]
    [AddCommGroup Y] [Module ℚ Y] [AddCommGroup V] [Module ℚ V]
    [LieRingModule L U] [LieModule ℚ L U] [LieRingModule L V] [LieModule ℚ L V]

structure Lift (L U : Type) [LieRing L] [LieAlgebra ℚ L]
    [AddCommGroup U] [Module ℚ U] [LieRingModule L U] [LieModule ℚ L U] (k : ℕ) where
  up : End ℚ (Chains ℚ L U)
  raises : ∀ w, up w ∈ grade ℚ L U (k+1)
  fill : ∀ w ∈ cycles ℚ L U k, boundary (up w) = w

private lemma split_submodules {M : Type} [AddCommGroup M] [Module ℚ M]
    (Z P : Submodule ℚ M) (d : P →ₗ[ℚ] Z) (h : Function.Surjective d) :
    ∃ s : M →ₗ[ℚ] P, ∀ v ∈ Z, (d (s v)).val = v := by
  obtain ⟨s,hs⟩ := LinearMap.exists_rightInverse_of_surjective d
    (LinearMap.range_eq_top.mpr h)
  obtain ⟨W,hW⟩ := Z.exists_isCompl
  refine ⟨s.comp (Z.projectionOnto W hW),?_⟩
  intro v hv
  have he : Z.projectionOnto W hW v = ⟨v,hv⟩ :=
    Submodule.projectionOnto_apply_left hW ⟨v,hv⟩
  rw [LinearMap.comp_apply,he]
  exact congrArg Subtype.val (LinearMap.congr_fun hs ⟨v,hv⟩)

lemma hasLift {k : ℕ} (h : cycles ℚ L U k ≤ boundaries ℚ L U k) :
    Nonempty (Lift L U k) := by
  let Z := cycles ℚ L U k
  let P := grade ℚ L U (k+1)
  let d : P →ₗ[ℚ] Z := (boundary.domRestrict P).codRestrict Z
    (fun x => chain (show boundary x.val ∈ boundaries ℚ L U k from ⟨x.val,x.property,rfl⟩))
  have surj : Function.Surjective d := by
    rintro ⟨v,hv⟩
    obtain ⟨w,hw,rfl⟩ := h hv
    exact ⟨⟨w,hw⟩,rfl⟩
  obtain ⟨s,hs⟩ := split_submodules Z P d surj
  exact ⟨⟨P.subtype.comp s,fun w => (s w).property,hs⟩⟩

def error (P : End ℚ (Chains ℚ L U)) : End ℚ (Chains ℚ L U) :=
  LinearMap.id - (boundary.comp P + P.comp boundary)

lemma error_apply (P : End ℚ (Chains ℚ L U)) (w : Chains ℚ L U) :
    error P w = w - (boundary (P w) + P (boundary w)) := rfl

lemma bottom {w : Chains ℚ L U} (hw : w ∈ grade ℚ L U 0) : boundary w = 0 := by
  induction hw using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨f,v,rfl⟩ := h
    simpa [CE.pure] using boundary_scalar (L:=L) (1:ℚ) v
  | zero => exact map_zero _
  | add _ _ _ _ h k => rw [map_add,h,k,zero_add]
  | smul _ _ _ h => rw [map_smul,h,smul_zero]

variable (S : Source I H U) (F : Program L I U) {k : ℕ}

lemma residual_cycle (hr : Raises F) (hc : ∀ i < k, Contracts (run S.self F) i)
    {w : Chains ℚ L U} (hw : w ∈ grade ℚ L U k) :
    error (run S.self F) w ∈ cycles ℚ L U k := by
  have h1 := boundary_mem (run_grade S.self F hr hw)
  rw [error_apply]
  constructor
  · refine Submodule.sub_mem _ hw (Submodule.add_mem _ h1 ?_)
    cases k with
    | zero => rw [bottom hw,map_zero];exact Submodule.zero_mem _
    | succ i => exact run_grade _ F hr (boundary_mem hw)
  · change boundary _ = 0
    rw [map_sub,map_add,square,zero_add]
    cases k with
    | zero => rw [bottom hw,map_zero,map_zero,sub_zero]
    | succ i =>
      have he := hc i (by omega) _ (boundary_mem hw)
      rw [square,map_zero,add_zero] at he
      exact sub_eq_zero.mpr he.symm

def correct (P : Lift L U k) : Program L I U :=
  fun j => F j + P.up.comp ((error (run S.self F)).comp
    ((project k).comp ((TensorProduct.mk ℚ (E ℚ L) U).flip (S.gen j))))

lemma correct_pure (P : Lift L U k) (i : ℕ) (j : I) (f : Fin i → L) :
    correct S F P j (ιMulti ℚ i f) = F j (ιMulti ℚ i f) +
      P.up (error (run S.self F) (if i=k then CE.pure ℚ f (S.gen j) else 0)) := by
  rw [←project_pure k f (S.gen j)]
  rfl

lemma raises_correct (P : Lift L U k) (hr : Raises F) : Raises (correct S F P) := by
  intro i j f
  rw [correct_pure]
  by_cases h : i=k
  · subst i
    exact Submodule.add_mem _ (hr _ _ _) (P.raises _)
  · rw [ite_eq_right h,map_zero,map_zero,add_zero]
    exact hr _ _ _

lemma lower_correct (P : Lift L U k) {i : ℕ} (hi : i ≠ k)
    {w : Chains ℚ L U} (hw : w ∈ grade ℚ L U i) :
    run S.self (correct S F P) w = run S.self F w := by
  induction hw using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨f,v,rfl⟩ := h
    simp only [CE.pure,run_pair,correct_pure,ite_eq_right hi,map_zero,add_zero]
  | zero => simp
  | add _ _ _ _ h k => rw [map_add,h,k,map_add]
  | smul _ _ _ h => rw [map_smul,h,map_smul]

lemma lower_boundary (P : Lift L U k) {i : ℕ} (hi : i ≤ k)
    {w : Chains ℚ L U} (hw : w ∈ grade ℚ L U i) :
    run S.self (correct S F P) (boundary w) = run S.self F (boundary w) := by
  cases i with
  | zero => rw [bottom hw,map_zero,map_zero]
  | succ i => exact lower_correct S F P (by omega) (boundary_mem hw)

lemma exact_seeds (P : Lift L U k) (hr : Raises F)
    (hc : ∀ i < k, Contracts (run S.self F) i) (f : Fin k → L) (j : I) :
    let x := CE.pure ℚ f (S.gen j)
    boundary (run S.self (correct S F P) x) +
      run S.self (correct S F P) (boundary x) = x := by
  let x := CE.pure ℚ f (S.gen j)
  have hx : x ∈ grade ℚ L U k := pure_mem _ _
  have he : run S.self (correct S F P) x =
      run S.self F x + P.up (error (run S.self F) x) := by
    unfold x
    rw [CE.pure,run_gen,run_gen,correct_pure,ite_eq_left rfl]
    rfl
  dsimp only
  rw [lower_boundary S F P le_rfl hx,he,map_add,P.fill _ (residual_cycle S F hr hc hx),
    error_apply]
  change _ = x
  abel

theorem program (n : ℕ) (h : ∀ k < n, cycles ℚ L U k ≤ boundaries ℚ L U k)
    (hs : Compatible L S.self) :
    ∃ F : Program L I U, Raises F ∧ ∀ i < n, Contracts (run S.self F) i := by
  induction n with
  | zero => exact ⟨0,fun _ _ _ => Submodule.zero_mem _,by simp⟩
  | succ n ih =>
    obtain ⟨F,hr,hc⟩ := ih (fun k hk => h k (by omega))
    obtain ⟨P⟩ := hasLift (h n (by omega))
    refine ⟨correct S F P,raises_correct S F P hr,fun i hi => ?_⟩
    by_cases he : i=n
    · subst i
      exact on_seeds _ _ hs (exact_seeds S F P hr hc)
    · intro v hv
      rw [lower_correct S F P he hv,lower_boundary S F P (by omega) hv]
      exact hc i (by omega) v hv

theorem specialize (T : Target S Y V) (h : Compatible L T)
    (i : ℕ) (hc : Contracts (run S.self F) i) : Contracts (run T F) i :=
  on_seeds _ _ h (fun _ _ => hc _ (pure_mem _ _))

end HaefligerThurston.Pinned.Natural
