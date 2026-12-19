import FourierLightCollapse
import ThinPlotModel
import PlaceInitialLevel
/-!
# The actual simultaneous tail group expanded at the prescribed chart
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

open ThinArray
variable {D B : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
  {α β γ : Weight ℕ}


def expansion (α : Weight ℕ) (j : ℕ) (g : tails α D B) :=
  Rapid.linearChange (ThinArray.stretch D B (α.val j)) ((rep g).val j)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ B] in
lemma rep_mul (g h : tails α D B) : ∀ᶠ j in cofinite,
    (rep (g*h)).val j = (rep g).val j * (rep h).val j := by
  change (rep (g*h)).val =ᶠ[cofinite] (rep g * rep h).val
  apply project_eq.mp
  rw [map_mul,rep_eq,rep_eq,rep_eq]

lemma expansion_law (α : Weight ℕ) :
    Law (expansion (D:=D) (B:=B) α) := by
  intro g h
  rw [←Nat.cofinite_eq_atTop]
  filter_upwards [rep_mul g h] with j e
  rw [expansion,e,map_mul];rfl

lemma expansion_radius (g : tails α D B) :
    ∃ R : ℝ, ∀ᶠ j in atTop, Rapid.Inside (expansion α j g).val R := by
  obtain ⟨w,h⟩ := arrays_iff.mp (rep g).property
  obtain ⟨R,hr,f⟩ := h.supports
  refine ⟨R,?_⟩
  rw [←Nat.cofinite_eq_atTop]
  filter_upwards [w.faster.eventually_le] with j e
  exact (fixes_linear _ (fixes_le (f j) (box_le e hr le_rfl)) (stretch_maps _ _)).inside

lemma expansion_decay (g : tails α D B) (a : ∀ j, (l j:ℝ)≤α.val j) :
    Rapid.Decays (fun j => (l j:ℝ)) (fun j => expansion α j g) := by
  obtain ⟨w,h⟩ := arrays_iff.mp (rep g).property
  let v := fun j => min (α.val j) (w.val j)
  have hv (j) : |v j| ≤ w.val j := by
    rw [abs_of_nonneg (le_min (α.positive j).le (w.nonneg j))]
    exact min_le_right _ _
  have q := (stretch_both hv h.decay).1
  apply Rapid.gauge_sub.mpr
  intro r
  apply Rapid.rate_of_eventual ((Rapid.gauge_sub.mp q r).relax
    (A:=fun j => (l j:ℝ)) (w.faster.eventually_le.mono (fun j e => (a j).trans e)))
  filter_upwards [w.faster.eventually_le] with j e
  dsimp only [expansion,v]
  rw [min_eq_left e]

theorem prescribed (D B : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (s : Placement.Linear.Initial.Stage α β γ) :
    Bounded s.level (expansion (D:=D) (B:=B) γ) := by
  refine ⟨?_,expansion_law _,fun g => expansion_decay g s.length.le,expansion_radius⟩
  have h : Tendsto (fun j => (s.level j:ℝ)) cofinite atTop :=
    tendsto_atTop_mono' _ s.fast.eventually_le α.proper.diverge
  rw [Nat.cofinite_eq_atTop] at h
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [h.eventually_ge_atTop (n:ℝ)] with j e
  exact Nat.cast_le.mp e

end Samples
end Light

end HaefligerThurston.Fourier.Tower
