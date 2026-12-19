import FourierGraphSpacing
/-!
# Explicit low-order thresholds and the controlled input from the smooth diagram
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

open Diagram.Grid HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples

variable {E V : Set (Ω ι)} {F H : Model ι (Fin (n+1))}
  {s : List (Knob ι)} {v : Fin (m+1)→Positions ι n}

open ThinArray.Slit.Analysis

def threshold (A B : ℕ→ℝ) := 1/(2*(1+A 1+inverseCost A B 1))

lemma threshold_pos (ha : ∀ r, 0≤A r) (hb : ∀ r, 0≤B r) :
    0<threshold A B := by
  have h := cost_nn (fee_nn ha) hb 1
  have c := ha 1
  unfold threshold inverseCost;positivity

lemma ready (ha : ∀ r, 0≤A r) (hb : ∀ r, 0≤B r) (hd : 0≤d) (h : d≤threshold A B) :
    Ready d A B := by
  have h₀ : 0≤ inverseCost A B 1 := cost_nn (fee_nn ha) hb 1
  have h₁ := ha 1
  have e := (le_div_iff₀ (by positivity : 0<2*(1+A 1+inverseCost A B 1))).mp h
  exact ⟨ha,hb,hd,by linarith [mul_nonneg hd h₀,mul_nonneg hd h₁],
    by linarith [mul_nonneg hd h₀],by linarith [mul_nonneg hd h₁]⟩

theorem sample_grid {F : Gauge.Plots ι X} {u : Fin (n+1)→X} {R : Gauge.Rates}
    {L : Set (Space ι)} (e : Gauge.Realizes F u L R d g) :
    Smooth d (Gauge.normCost ι R n) (normalizeAt (sample (torusFamily g) id)) := by
  obtain ⟨Y,a,b⟩ := render e
  have h := faithful Diagram.Grid.injects (a.trans (recover_plot e.tracks).symm)
  rwa [←h]

variable [Nonempty ι]

theorem transfer_grid {F : Gauge.Plots ι X} {u : Fin (n+1)→X} {R : Gauge.Rates}
    {L : Set (Space ι)} (e : Gauge.Realizes F u L R d g)
    (h : ∀ w∈s, SmoothWeight w) (hv : ∀ j, v j∈trees _ s)
    (hd : 0≤d) (h₀ : d≤threshold (Gauge.normCost ι R n) (price h n m)) :
    Applied d (output (Gauge.normCost ι R n) (price h n m)) (torusFamily g) v :=
  Graph.apply h hv (sample_grid e) (ready (Gauge.norm_nn ι _ n) (price_nn h n m) hd h₀)

open Tower Filter
variable [DecidableEq ι] {J : Type} {t : Bootstrap.Parameters} {Q : Round.Plan ι t}

theorem late (τ : Trace Q J) (n m : ℕ) (h : ∀ w∈s, SmoothWeight w) :
    ∀ᶠ q in cofinite, Ready (Gauge.shrink τ q) (Gauge.normCost ι (Gauge.final τ) n)
      (price h n m) := by
  have he := τ.family.diverge.const_mul_atTop (by norm_num : (0:ℝ)<1/10)
  have hp := threshold_pos (Gauge.norm_nn ι (Gauge.final τ) n) (price_nn h n m)
  filter_upwards [(Real.tendsto_exp_neg_atTop_nhds_zero.comp he).eventually_le_const hp]
    with q hq
  apply ready (Gauge.norm_nn ι _ n) (price_nn h n m) (Gauge.shrink_pos _ _).le
  simpa only [Gauge.shrink,neg_mul,Function.comp_apply] using hq

end HaefligerThurston.Fourier.Graph
