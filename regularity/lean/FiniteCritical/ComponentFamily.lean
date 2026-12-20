import FiniteCritical.ComponentJets
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Families of compactly supported finite-order diffeomorphisms

Joint continuity of the forward jets on one common compact support
implies joint continuity of the inverse jets. This lets the based paths
and their relative homotopies use the usual forward-jet condition.
-/

noncomputable section
namespace Critical.Component

open Equiv Metric Set
open scoped ContDiff
open Critical.Shift

variable {T U E : Type} [TopologicalSpace T] [TopologicalSpace U]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n r : ℕ}

structure Family (r : ℕ) (p : T → Perm E) : Prop where
  support : ∃ R : ℝ, ∀ t, Supported (closedBall (0:E) R) (p t)
  jets : Jets r (fun t => (p t : E → E))
  back : ∀ t, ContDiff ℝ r ((p t).symm : E → E)

namespace Family

variable {p q : T → Perm E}

theorem precomp (h : Family r p) {s : U → T} (hs : Continuous s) : Family r (p ∘ s) := by
  obtain ⟨R,hR⟩ := h.support
  exact ⟨⟨R,fun u => hR (s u)⟩, h.jets.precomp hs, fun u => h.back (s u)⟩

theorem one (r : ℕ) : Family r (fun _ : T => (1:Perm E)) :=
  ⟨⟨0,fun _ => Supported.one _⟩, Jets.const contDiff_id, fun _ => contDiff_id⟩

theorem mul (h : Family r p) (k : Family r q) :
    Family r (fun t => p t * q t) := by
  obtain ⟨R,hR⟩ := h.support
  obtain ⟨S,hS⟩ := k.support
  exact ⟨⟨max R S,fun t => ((hR t).mono (closedBall_subset_closedBall (le_max_left _ _))).mul
    ((hS t).mono (closedBall_subset_closedBall (le_max_right _ _)))⟩, h.jets.comp k.jets,
    fun t => (k.back t).comp (h.back t)⟩

theorem displacement (h : Family r p) :
    Jets r (fun t => (p t : E → E) - id) := h.jets.sub (Jets.const contDiff_id)

private theorem derivative_pair {f : Perm E}
    (hf : ContDiff ℝ (r+1 : ℕ) (f : E → E)) (hg : ContDiff ℝ (r+1 : ℕ) (f.symm : E → E))
    (x : E) :
    (fderiv ℝ f.symm (f x)).comp (fderiv ℝ f x) = ContinuousLinearMap.id ℝ E := by
  have hh := ((hg.differentiable (by simp) (f x))).hasFDerivAt.comp x
    (hf.differentiable (by simp) x).hasFDerivAt
  have e : f.symm ∘ f = id := funext f.symm_apply_apply
  rw [e] at hh
  exact hh.unique (hasFDerivAt_id _)

private theorem derivative_reverse {f : Perm E}
    (hf : ContDiff ℝ (r+1 : ℕ) (f : E → E)) (hg : ContDiff ℝ (r+1 : ℕ) (f.symm : E → E))
    (x : E) :
    (fderiv ℝ f x).comp (fderiv ℝ f.symm (f x)) = ContinuousLinearMap.id ℝ E := by
  have h := derivative_pair (f:=f.symm) hg hf (f x)
  rw [f.symm_apply_apply] at h
  exact h

private theorem inverse_derivative {f : Perm E}
    (hf : ContDiff ℝ (r+1 : ℕ) (f : E → E)) (hg : ContDiff ℝ (r+1 : ℕ) (f.symm : E → E)) :
    fderiv ℝ f.symm = (ContinuousLinearMap.inverse ∘ fderiv ℝ f) ∘ f.symm := by
  funext x
  have h := ContinuousLinearMap.inverse_eq (derivative_reverse hf hg (f.symm x))
    (derivative_pair hf hg (f.symm x))
  rw [f.apply_symm_apply] at h
  exact h.symm

variable [FiniteDimensional ℝ E]

/-- Project the closed graph over a slightly enlarged compact ball. -/
theorem inv_value (h : Family r p) :
    Continuous (fun x : T × E => (p x.1).symm x.2) := by
  obtain ⟨R,hR⟩ := h.support
  let B := closedBall (0:E) (R+1)
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  rw [continuous_iff_isClosed]
  intro A hA
  let C : Set ((T × E) × B) := {y | y.2.val ∈ A ∧ p y.1.1 y.2.val = y.1.2}
  let D : Set (T × E) := {x | R+1 ≤ ‖x.2‖ ∧ x.2 ∈ A}
  have hu : Continuous (fun y : (T × E) × B => p y.1.1 y.2.val) :=
    h.jets.value.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  have hc : IsClosed C := (hA.preimage (continuous_subtype_val.comp continuous_snd)).inter
    (isClosed_eq hu (continuous_snd.comp continuous_fst))
  have hd : IsClosed D := (isClosed_le continuous_const continuous_snd.norm).inter
    (hA.preimage continuous_snd)
  have e : (fun x : T × E => (p x.1).symm x.2) ⁻¹' A = Prod.fst '' C ∪ D := by
    ext x
    constructor
    · intro hx
      let y := (p x.1).symm x.2
      have hy : y ∈ A := hx
      have he : p x.1 y = x.2 := (p x.1).apply_symm_apply _
      by_cases hm : y ∈ B
      · exact Or.inl ⟨(x,⟨y,hm⟩),⟨hy,he⟩,rfl⟩
      have k : R+1 < ‖y‖ := by simpa only [B,mem_closedBall_zero_iff,not_le] using hm
      have hg : y = x.2 := (hR x.1 y (by rw [mem_closedBall_zero_iff];linarith)).symm.trans he
      exact Or.inr (show R+1 ≤ ‖x.2‖ ∧ x.2 ∈ A from hg ▸ And.intro k.le hy)
    rintro (⟨⟨z,y⟩,⟨hy,he⟩,rfl⟩|⟨hr,hx⟩)
    · change (p z.1).symm z.2 ∈ A
      change p z.1 y.val = z.2 at he
      rwa [← he,(p z.1).symm_apply_apply]
    · have hs : (p x.1).symm x.2 = x.2 :=
        (hR x.1).inv x.2 (by rw [mem_closedBall_zero_iff]; linarith)
      change (p x.1).symm x.2 ∈ A
      rwa [hs]
  rw [e]
  exact (isClosedMap_fst_of_compactSpace C hc).union hd

theorem inv_jets (h : Family r p) : Jets r (fun t => ((p t).symm : E → E)) := by
  let u := fun t => ((p t).symm : E → E)
  have hu : Continuous (Function.uncurry u) := h.inv_value
  have h0 : Joint u 0 := (continuousMultilinearCurryFin0 ℝ E E).symm.continuous.comp hu
  refine ⟨h.back,?_⟩
  cases r with
  | zero =>
    intro n hn
    rw [Nat.eq_zero_of_le_zero hn]
    exact h0
  | succ r =>
    let v := fun t => ContinuousLinearMap.inverse ∘ fderiv ℝ (p t)
    have hv : Jets r v := h.jets.derivative.apply_local (fun t x =>
      (ContinuousLinearMap.IsInvertible.of_inverse
        (derivative_reverse (h.jets.regular t) (h.back t) x)
        (derivative_pair (h.jets.regular t) (h.back t) x)).contDiffAt_map_inverse)
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      cases n with
      | zero => exact h0
      | succ n =>
        have hn' := Nat.le_of_succ_le_succ hn
        have d : Joint (fun t => v t ∘ u t) n :=
          joint_comp (fun t => Calculus.lower (h.back t) (Nat.le_of_succ_le hn))
            (fun t _ => ((hv.lower hn').regular t).contDiffAt)
            (fun k hk => ih k (Nat.lt_succ_of_le hk) (hk.trans (Nat.le_of_succ_le hn)))
            (fun k hk => ((hv.lower hn').joint k hk).comp
              ((continuous_fst (X:=T) (Y:=E)).prodMk hu))
        have e (t : T) : fderiv ℝ (u t) = v t ∘ u t :=
          inverse_derivative (h.jets.regular t) (h.back t)
        change Joint u (n+1)
        unfold Joint
        simp_rw [iteratedFDeriv_succ_eq_comp_right,e]
        exact (continuousMultilinearCurryRightEquiv' ℝ n E E).symm.continuous.comp d

theorem inv (h : Family r p) : Family r (fun t => (p t)⁻¹) := by
  obtain ⟨R,hR⟩ := h.support
  exact ⟨⟨R,fun t => (hR t).inv⟩,h.inv_jets,fun t => h.jets.regular t⟩

end Family
end Critical.Component
