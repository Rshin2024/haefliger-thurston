import FourierGaugeNormalize
/-!
# Controlled families are smooth periodic plots in all variables
-/
noncomputable section
namespace HaefligerThurston.Fourier.Gauge
open Rapid AffinePlot AffinePlot.Sheets Smooth Prefix Prefix.Torus Prefix.Phase
open scoped Topology ContDiff NNReal Classical

variable {ι X Y : Type} [Fintype ι] {n m k j r K : ℕ}
  {a b c d ε : ℝ} {A B : ℕ → ℝ} {g h f v : Lifts ι}
  {S : Set (Space ι)} {R T : Rates} {γ : Setup ι} {p q u v' : Actual ι}

open Tower.Mix

structure Realizes (F : Plots ι X) (v : Fin (m+1)→X) (S : Set (Space ι))
    (R : Rates) (d : ℝ) (w : Point m→Lifts ι) : Prop where
  tracks : Tracks F v w
  vertex : ∀ j, w (corner j)=pick (F.vertex (v j))
  smooth : ∃ U : Total ι m→Space ι, ContDiff ℝ ∞ U ∧
    ∀ t : Point m, ∀ x, U (t.val,x)=action (w t) x
  small : ∀ t, torusGauge (w t) 1 ≤ 1/8
  forward : ∀ t r, torusGauge (w t) r ≤ R.high r
  reverse : ∀ t r, torusGauge (w t)⁻¹ r ≤ reverseCost ι R r
  commutes : ∀ t, Fourier.commutes S (action (w t)) ∧ Fourier.commutes S (action (w t)⁻¹)
  variation : Varies d (R.joint m) w (w (corner 0))
  normalized : Extension d (normCost ι R m)
    (fun t => AffinePlot.Sheets.displacement (w t * (w (corner 0))⁻¹))

theorem realize [DecidableEq ι] [Nonempty ι] {F : Plots ι X}
    (he : k≤γ.cutoff) (h : γ.control.ok k F) (v : Fin (m+1)→X) :
    ∃ w : Point m→Lifts ι, Realizes F v γ.sym (γ.rates γ.cutoff) γ.scale w := by
  have a := (Setup.actual he h).weak he
  have e := γ.live le_rfl
  obtain ⟨w,b,c,d⟩ := a.blends v (v 0)
  have p (j) : w (corner j)=pick (F.vertex (v j)) :=
    ((torus ι).selected_eq ((c _).short e) (b.corner_value _)).symm
  rw [←p] at d
  exact ⟨w,b,p,smooth_action d,fun t => (c t).small.trans e,
    fun t => (c t).high,fun t => (c t).inverse e,
    fun t => ⟨(c t).symmetry,Tower.Scope.commute_inv (c t).symmetry⟩,
    d,d.normalized (c _) e⟩


open Tower
variable {J : Type} [DecidableEq ι] [Nonempty ι]
  {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
  {z : Row J} {τ : Trace Q J}

def uniform (τ : Trace Q J) (K : ℕ) := (start τ K).atDepth K

lemma actual {F : Plots ι X} (S : Set (Space ι)) (q : Row J) (he : k≤K)
    (h : (setup τ K S q).control.ok k F) (v : Fin (m+1)→X) :
    ∃ w : Point m→Lifts ι, Realizes F v S (uniform τ K) (shrink τ q) w :=
  realize he h v

def controlled (τ : Trace Q J) (q : Row J) (S : Set (Space ι)) :=
  (setup τ (Diagram.diagramRate Q.p) S q).control

def final (τ : Trace Q J) := uniform τ (Diagram.diagramRate Q.p)

theorem read {F : Plots ι X}
    (h : (controlled τ z S).ok (Diagram.diagramRate Q.p) F)
    (v : Fin (m+1)→X) :
    ∃ w : Point m→Lifts ι, Realizes F v S (final τ) (shrink τ z) w :=
  actual S z le_rfl h v

end HaefligerThurston.Fourier.Gauge
