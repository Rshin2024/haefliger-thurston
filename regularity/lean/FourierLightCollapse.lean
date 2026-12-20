import FourierLightLive
import ThinArrayScaling
/-!
# One fixed spatial chart for an entire finite bar class
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Smooth AffinePlot.Sheets Prefix Prefix.Graded Prefix.Torus
open scoped Classical Topology ContDiff
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
    {i r n k K : ℕ} {g : Lifts ι} {ε d : ℝ}

namespace Light
open AffinePlot AffinePlot.Stairs
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {A W T : ℝ} {p m b N : ℕ}

open Tail.Bar
variable {G H : Type} [Group G] [Group H] {l : ℕ→ℕ}

namespace Samples
variable {P : Finset G} {u : ℕ→G→H}

variable {a : ℕ→G→Pieces ι}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℕ→G→Rapid.Diff E} {e : E ≃L[ℝ] Space ι}


structure Bounded (l : ℕ→ℕ) (F : ℕ→G→Rapid.Diff E) : Prop where
  levels : Tendsto l atTop atTop
  exact : Law F
  rapid : ∀ g, Rapid.Decays (fun j => (l j:ℝ)) (fun j => F j g)
  bounded : ∀ g, ∃ R : ℝ, ∀ᶠ j in atTop, Rapid.Inside (F j g).val R

def map (e : E ≃L[ℝ] Space ι) (F : ℕ→G→Rapid.Diff E) (j : ℕ) (g : G) :=
  Rapid.linearChange e (F j g)

omit [FiniteDimensional ℝ E] [DecidableEq ι] [Nonempty ι] in
lemma small_copy (d : E ≃L[ℝ] Space ι) {R : ℝ} (h : 0≤R) :
    ∃ e : E ≃L[ℝ] Space ι, Set.MapsTo e (Metric.closedBall 0 R) (supportBall ι) := by
  let r := ‖d.toContinuousLinearMap‖ * R
  have hr : 0≤r := mul_nonneg (norm_nonneg _) h
  let t := (r+1)⁻¹/16
  have ht : 0<t := by unfold t;positivity
  let e : Space ι ≃ₗ[ℝ] Space ι := LinearEquiv.smulOfUnit (Units.mk0 t ht.ne')
  refine ⟨d.trans e.toContinuousLinearEquiv,?_⟩
  intro x hx
  rw [supportBall,mem_ball_zero_iff]
  change ‖t • d x‖ < _
  rw [norm_smul,norm_of_nonneg ht.le]
  have u : ‖d x‖≤r := mem_closedBall_zero_iff.mp (Rapid.linear_region d R hx)
  apply (mul_le_mul_of_nonneg_left (u.trans (le_add_of_nonneg_right zero_le_one)) ht.le).trans_lt
  rw [show t=(r+1)⁻¹/16 from rfl,div_mul_eq_mul_div,inv_mul_cancel₀ (by positivity)]
  norm_num

omit [FiniteDimensional ℝ E] [DecidableEq ι] [Nonempty ι] in
lemma Bounded.law (h : Bounded l F) (e : E ≃L[ℝ] Space ι) : Law (map e F) := by
  intro g k
  filter_upwards [h.exact g k] with j hj
  rw [map,hj,map_mul];rfl

omit [DecidableEq ι] [Nonempty ι] in
lemma Bounded.fast (h : Bounded l F) (e : E ≃L[ℝ] Space ι) :
    Fast l (read (h.law e)) := by
  apply read_fast _ h.levels
  intro g
  apply Rapid.gauge_sub.mpr
  intro n
  exact (Rapid.rate_scale (Rapid.linearCost_nn e n)
    (Rapid.gauge_sub.mp (h.rapid g) n)).smaller (fun j => Rapid.linear_gauge _ _ _)

omit [FiniteDimensional ℝ E] [DecidableEq ι] [Nonempty ι] in
lemma Bounded.fits (h : Bounded l F) (d : E ≃L[ℝ] Space ι) (P : List G) :
    ∃ e : E ≃L[ℝ] Space ι, ∀ g∈P, g∈active (h.law e) := by
  choose R f using h.bounded
  obtain ⟨B,hB⟩ := (P.finite_toSet.image R).exists_le
  obtain ⟨e,he⟩ := small_copy d (le_max_left 0 B)
  refine ⟨e,fun g hg => ?_⟩
  have le : R g≤max 0 B := (hB _ ⟨_,hg,rfl⟩).trans (le_max_right ..)
  change ∀ᶠ j in atTop, map e F j g ∈ localGroup ι
  filter_upwards [f g] with j hj
  exact ThinArray.fixes_linear e (Rapid.Inside.fixes (hj.enlarge le)) he

omit [FiniteDimensional ℝ E] [DecidableEq ι] [Nonempty ι] in
theorem Bounded.reduce (h : Bounded l F) (d : E ≃L[ℝ] Space ι) {z : Tail.Bar G}
    (hz : z∈grade G n) (he : diff G z=0) :
    ∃ (e : E ≃L[ℝ] Space ι) (y : Tail.Bar (active (h.law e))),
      y∈grade _ n ∧ diff _ y=0 ∧ Tail.Bar.push (active (h.law e)).subtype y=z := by
  obtain ⟨P,f⟩ := ThinArray.labels (H:=G) z
  obtain ⟨e,p⟩ := h.fits d P
  exact ⟨e,enter (h.law e) hz he p f⟩

end Samples
end Light

end HaefligerThurston.Fourier.Tower
