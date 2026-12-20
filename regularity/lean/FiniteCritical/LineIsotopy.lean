import FiniteCritical.LineGroup

/-!
# Straight interpolation of arbitrary compactly supported line diffeomorphisms

The same convex interpolation works for families with a common compact
support. In particular, it works for paths with fixed endpoints.
-/

noncomputable section
namespace Critical.Line

open Equiv Metric Set Component
open scoped ContDiff unitInterval

variable {r : ℕ} {f g : Perm ℝ} {T : Type} [TopologicalSpace T]

def mix (f g : Perm ℝ) (t : I) : ℝ → ℝ :=
  (1 - (t:ℝ)) • (f : ℝ → ℝ) + (t:ℝ) • (g : ℝ → ℝ)

theorem mix_apply (f g : Perm ℝ) (t : I) (x : ℝ) :
    mix f g t x = (1 - (t:ℝ)) * f x + (t:ℝ) * g x := rfl

theorem mix_zero (f g : Perm ℝ) : mix f g 0 = f := by
  funext x
  simp [mix_apply]

theorem mix_one (f g : Perm ℝ) : mix f g 1 = g := by
  funext x
  simp [mix_apply]

theorem mix_self (f : Perm ℝ) (t : I) : mix f f t = f := by
  funext x
  rw [mix_apply]
  ring

theorem mix_pos (hr : 1 ≤ r) (hf : Member r f) (hg : Member r g) (t : I) (x : ℝ) :
    0 < deriv (mix f g t) x := by
  have df := ((Calculus.lower hf.regular hr).differentiable (by simp) x).hasDerivAt
  have dg := ((Calculus.lower hg.regular hr).differentiable (by simp) x).hasDerivAt
  have hd : HasDerivAt (mix f g t) ((1-(t:ℝ))*deriv f x + (t:ℝ)*deriv g x) x :=
    (df.const_mul _).add (dg.const_mul _)
  rw [hd.deriv]
  have hn := sub_nonneg.mpr t.property.2
  have hp := hf.deriv_pos hr x
  have hq := hg.deriv_pos hr x
  rcases t.property.1.eq_or_lt with ht | ht
  · rw [← ht, sub_zero, one_mul, zero_mul, add_zero]
    exact hp
  exact add_pos_of_nonneg_of_pos (mul_nonneg hn hp.le) (mul_pos ht hq)

theorem interpolate (hr : 1 ≤ r) {p q : T → Perm ℝ} (hp : Family r p) (hq : Family r q)
    {t : T → I} (ht : Continuous t) :
    ∃ w : T → Perm ℝ, Family r w ∧ ∀ z, (w z : ℝ → ℝ) = mix (p z) (q z) (t z) := by
  let u := fun z => mix (p z) (q z) (t z)
  have hθ := continuous_subtype_val.comp ht
  have hu : Jets r u := (hp.jets.smul (continuous_const.sub hθ)).add (hq.jets.smul hθ)
  obtain ⟨R,hR⟩ := hp.support
  obtain ⟨S,hS⟩ := hq.support
  have hout (z : T) : ∀ x ∉ closedBall (0:ℝ) (max R S), u z x = x := by
    intro x hx
    have h₁ := (hR z).mono (closedBall_subset_closedBall (le_max_left R S))
    have h₂ := (hS z).mono (closedBall_subset_closedBall (le_max_right R S))
    rw [show u z = mix (p z) (q z) (t z) from rfl,mix_apply,h₁ x hx,h₂ x hx]
    ring
  have hd (z : T) (x : ℝ) : 0 < deriv (u z) x :=
    mix_pos hr ⟨⟨R,hR z⟩,hp.jets.regular z,hp.back z⟩
      ⟨⟨S,hS z⟩,hq.jets.regular z,hq.back z⟩ (t z) x
  choose w hw hi using fun z => regular_perm hr (hu.regular z) (hd z) (hout z)
  refine ⟨w,⟨⟨max R S,?_⟩,?_,hi⟩,hw⟩
  · intro z
    change ∀ x ∉ closedBall (0:ℝ) (max R S), (w z : ℝ → ℝ) x = x
    rw [hw z]
    exact hout z
  · rw [show (fun z => (w z : ℝ → ℝ)) = u from funext hw]
    exact hu

/-- Every element lies in the identity component via the actual straight path. -/
theorem straight (hr : 1 ≤ r) (hf : Member r f) :
    ∃ p : Paths ℝ r, p.val 1 = f ∧
      ∀ t : I, ∀ x : ℝ, p.val t x = (1-(t:ℝ))*x + (t:ℝ)*f x := by
  obtain ⟨R,hR⟩ := hf.supp
  have hp : Family r (fun _ : I => f) :=
    ⟨⟨R,fun _ => hR⟩,Jets.const hf.regular,fun _ => hf.back⟩
  obtain ⟨w,hw,he⟩ := interpolate hr (Family.one _) hp continuous_id
  have h0 : w 0 = 1 := Perm.ext (congrFun ((he 0).trans (mix_zero _ _)))
  refine ⟨⟨w,h0,hw⟩,Perm.ext (congrFun ((he 1).trans (mix_one _ _))),?_⟩
  exact fun t x => congrFun (he t) x

theorem group_eq_component (hr : 1 ≤ r) : compactGroup r = component ℝ r := by
  apply Subgroup.ext
  intro g
  constructor
  · intro hg
    obtain ⟨p,hp,_⟩ := straight hr hg
    exact ⟨p,hp⟩
  · intro hg
    let x : component ℝ r := ⟨g,hg⟩
    exact ⟨component_support x,(component_regular x).1,(component_regular x).2⟩

theorem relative (hr : 1 ≤ r) (p q : Paths ℝ r)
    (he : p.val 1 = q.val 1) : Relative p q := by
  obtain ⟨H,hH,hh⟩ := interpolate hr ((family q).precomp (continuous_snd (X:=I)))
    ((family p).precomp continuous_snd) continuous_fst
  refine ⟨H,hH,?_,?_,?_,?_⟩
  · intro t
    exact Perm.ext (congrFun ((hh (0,t)).trans (mix_zero _ _)))
  · intro t
    exact Perm.ext (congrFun ((hh (1,t)).trans (mix_one _ _)))
  · intro s
    apply Perm.ext
    have h : (H (s,0) : ℝ → ℝ) = mix (q.val 0) (p.val 0) s := hh (s,0)
    rw [start, start, mix_self] at h
    exact congrFun h
  · intro s
    apply Perm.ext
    have h : (H (s,1) : ℝ → ℝ) = mix (q.val 1) (p.val 1) s := hh (s,1)
    rw [he, mix_self] at h
    exact congrFun h

end Critical.Line
