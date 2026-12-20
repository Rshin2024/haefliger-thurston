import Family.AInterface
import Family.CDet

/-! For disjoint moved sets the first logarithmic Jacobian is unchanged
by the second map. Differentiate this exact identity in order d. -/
noncomputable section
namespace HTFamily
open Filter
open scoped Topology

variable {d : ℕ} [NeZero d]

theorem forms_id : forms (1 : Maps d) = 0 := by
  have he : (fun y => Real.log |jac (1 : D d) y|) = fun _ => (0 : ℝ) := by
    funext y
    change Real.log |(fderiv ℝ (id : E d → E d) y).det| = 0
    rw [fderiv_id, show (ContinuousLinearMap.id ℝ (E d)).det = 1 from LinearMap.det_id,
      abs_one, Real.log_one]
  funext n x i
  change form (1 : D d) x i = 0
  rw [form, he, iteratedFDeriv_const_of_ne (NeZero.ne d)]
  rfl

omit [NeZero d] in
private theorem disjoint_jac {f g : D d} {C : ℝ} (hg : ctrl C g)
    (h : ∀ x, f x = x ∨ g x = x) (x : E d) : jac f (g x) = jac f x := by
  have fixed (y : E d) (hy : g y ≠ y) : jac f y = 1 := by
    have ef : (f : E d → E d) =ᶠ[𝓝 y] id :=
      ((isOpen_ne_fun hg.1.regular.continuous continuous_id).eventually_mem hy).mono
        (fun z hz => (h z).resolve_right hz)
    rw [jac, ef.fderiv_eq, fderiv_id]
    exact LinearMap.det_id
  by_cases hx : g x = x
  · rw [hx]
  rw [fixed x hx, fixed (g x) (fun e => hx (g.injective e))]

theorem uniformD.forms_disjoint {f g : Maps d} (hf : uniformD f) (hg : uniformD g)
    (h : ∀ n x, f n x = x ∨ g n x = x) :
    forms (f*g) = forms f + forms g := by
  obtain ⟨_, _, hf⟩ := hf
  obtain ⟨_, _, hg⟩ := hg
  funext n x i
  have comp : (fun y => Real.log |jac (f n) y|) ∘ (g n) =
      (fun y => Real.log |jac (f n) y|) := by
    funext y
    rw [Function.comp_apply, disjoint_jac (hg n) (h n)]
  change form (f n * g n) x i = form (f n) x i + form (g n) x i
  unfold form
  rw [logJac_mul (hf n) (hg n), comp, iteratedFDeriv_add (hf n).log_regular (hg n).log_regular]
  rfl

end HTFamily
