import EvaluationFlow
import Mathlib.Analysis.ODE.ExistUnique

/-!
# From a smooth global ODE solution to compactly supported diffeomorphisms

Uniqueness from Picard-Lindelöf gives the group law, inverse and exact
support. The smooth existence theorem for the global solution is separate.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth Set Metric
open scoped ContDiff NNReal
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Field ι} {r z : ℝ}

lemma vector_zero (h : X ∈ onBall ι r) {x : Space ι} (hx : r < dist x 0) :
    vector X x = 0 := by
  simp [vector, out h _ hx]

lemma velocity_lipschitz (h : X ∈ onBall ι r) (z : ℝ) :
    ∃ k : ℝ≥0, LipschitzWith k (fun x => (-z) • vector X x) := by
  let f := fun x => (-z) • vector X x
  have hc : HasCompactSupport f := by
    apply HasCompactSupport.intro (isCompact_closedBall 0 r)
    intro x hx
    have hu := lt_of_not_ge (mt mem_closedBall.mpr hx)
    simp [f, vector_zero h hu]
  have hd : ContDiff ℝ ∞ f := (contDiff_const (c:= -z)).smul (vector_smooth X)
  obtain ⟨c,hc⟩ := (hc.fderiv ℝ).exists_bound_of_continuous (hd.continuous_fderiv (by simp))
  refine ⟨c.toNNReal, lipschitzWith_of_nnnorm_fderiv_le (hd.differentiable (by simp)) ?_⟩
  intro x
  exact (show ‖fderiv ℝ f x‖ ≤ (c.toNNReal : ℝ) from (hc x).trans (Real.le_coe_toNNReal _))

namespace Flow
variable (Φ : Flow z X)

theorem unique (h : X ∈ onBall ι r) {γ : ℝ → Space ι}
    (hd : ∀ t, HasDerivAt γ ((-z) • vector X (γ t)) t) :
    (fun t => Φ.map t (γ 0)) = γ := by
  obtain ⟨k,hk⟩ := velocity_lipschitz h z
  exact ODE_solution_unique_univ (v:=fun _ x => (-z) • vector X x)
    (s:=fun _ => univ) (t₀:=0) (fun _ => hk.lipschitzOnWith)
    (fun t => ⟨Φ.velocity t _, trivial⟩) (fun t => ⟨hd t, trivial⟩) (Φ.start _)

theorem add (h : X ∈ onBall ι r) (s t : ℝ) (x : Space ι) :
    Φ.map s (Φ.map t x) = Φ.map (s+t) x := by
  have e := Φ.unique (γ:=fun u => Φ.map (u+t) x) h
    (fun u => (Φ.velocity (u+t) x).comp_add_const u t)
  simpa only [zero_add] using congrFun e s

theorem fixed (h : X ∈ onBall ι r) (s : ℝ) {x : Space ι} (hx : r < dist x 0) :
    Φ.map s x = x := by
  have hd (t : ℝ) : HasDerivAt (fun _ : ℝ => x) ((-z) • vector X x) t := by
    rw [vector_zero h hx, smul_zero]
    exact hasDerivAt_const t x
  exact congrFun (Φ.unique h hd) s

def diffeo (h : X ∈ onBall ι r) (s : ℝ) : Space ι ≃ₜ Space ι where
  toFun := Φ.map s
  invFun := Φ.map (-s)
  left_inv x := by rw [Φ.add h, neg_add_cancel, Φ.start]
  right_inv x := by rw [Φ.add h, add_neg_cancel, Φ.start]
  continuous_toFun := (Φ.slice s).continuous
  continuous_invFun := (Φ.slice (-s)).continuous

theorem diffeo_regular (h : X ∈ onBall ι r) (s : ℝ) :
    ContDiff ℝ ∞ (Φ.diffeo h s) ∧ ContDiff ℝ ∞ (Φ.diffeo h s).symm ∧
    ∀ x : Space ι, r < dist x 0 → Φ.diffeo h s x = x :=
  ⟨Φ.slice s, Φ.slice (-s), fun _ hx => Φ.fixed h s hx⟩

def reverse : Flow (-z) X where
  map t := Φ.map (-t)
  regular := Φ.regular.comp (contDiff_fst.neg.prodMk contDiff_snd)
  start x := by rw [neg_zero, Φ.start]
  velocity s x := by
    have h := (Φ.velocity (-s) x).scomp s (hasDerivAt_id' s).neg
    apply h.congr_deriv
    simp

end Flow
end HaefligerThurston.Evaluation
