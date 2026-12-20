import FourierGraphAction
/-!
# Arbitrarily thin low-order actor charts for a fixed number of operations
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open AffinePlot Rapid
variable {X Y : Type} {n m k j r : ℕ} {d c ε : ℝ} {A B C : ℕ→ℝ}
  {p : Point n→Actual ι} {g : Point n→Lifts ι}
  {γ : Point m→Ω ι→Point n}

open Diagram.Bary Diagram.Grid
open scoped Classical
variable {a : List (Knob ι)} {v : Fin (m+1) → Positions ι n}

variable [DecidableEq ι] [Nonempty ι] {R : Gauge.Setup ι} {F : Gauge.Plots ι X}

theorem actual_tight (e : k≤R.cutoff) (h : R.control.ok k F) (f : Fin (m+1)→X) :
    ∃ w : Point m → Lifts ι, Gauge.Realizes F f R.sym (R.rates k) R.scale w ∧
      ∀ t, torusGauge (w t) 1 ≤ (R.rates k).small := by
  obtain ⟨w,b,c,d⟩ := (Gauge.Setup.actual e h).blends f (f 0)
  have p (j) : w (corner j)=Tower.Mix.pick (F.vertex (f j)) :=
    ((torus ι).selected_eq ((c _).short (R.live e)) (b.corner_value _)).symm
  rw [←p] at d
  exact ⟨w,⟨b,p,Gauge.smooth_action d,fun t => (c t).small.trans (R.live e),
    fun t => (c t).high,fun t => (c t).inverse (R.live e),
    fun t => ⟨(c t).symmetry,Tower.Scope.commute_inv (c t).symmetry⟩,
    d,d.normalized (c _) (R.live e)⟩,fun t => (c t).small⟩

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
lemma cutoff (k : ℕ) (h : 0<ε) : ∃ K≥k, 3^k*Gauge.threshold K ≤ ε := by
  have a := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3)
  obtain ⟨K,hk,f⟩ := ((Filter.eventually_ge_atTop k).and
    (a.eventually_ge_atTop (3^k*(1/8)/ε))).exists
  refine ⟨K,hk,?_⟩
  rw [Gauge.threshold,←mul_div_assoc,div_le_iff₀ (by positivity),mul_comm ε]
  exact (div_le_iff₀ h).mp f

variable {J : Type} {t : Bootstrap.Parameters} {Q : Tower.Round.Plan ι t}
  {τ : Tower.Trace Q J} {q : Tower.Row J} {S : Set (Space ι)} {K : ℕ}

theorem small_chart (h : k≤K) (e : 3^k*Gauge.threshold K ≤ ε)
    (f : Fin (m+1)→X) (a : (Gauge.setup τ K S q).control.ok k F) :
    ∃ w : Point m→Lifts ι,
      Gauge.Realizes F f S ((Gauge.start τ K).atDepth k) (Gauge.shrink τ q) w ∧
      ∀ t, torusGauge (w t) 1 ≤ ε := by
  obtain ⟨w,u,r⟩ := actual_tight h a f
  refine ⟨w,u,fun t => (r t).trans ?_⟩
  rw [Gauge.Setup.rates,Gauge.Rates.small_depth]
  exact e

end HaefligerThurston.Fourier.Graph
