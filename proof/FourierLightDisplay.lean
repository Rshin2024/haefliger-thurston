import FourierLightSetup
import ChainGate
/-!
# Chart and cut thresholds hold at every stage including stage zero
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Smooth AffinePlot.Sheets Prefix Prefix.Graded Prefix.Torus
open scoped Classical Topology ContDiff
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
    {i r n k K : ℕ} {g : Lifts ι} {ε d : ℝ}

namespace Light
variable {j : J} {q z : Row Unit} {u : Light Q J}

open Gauge Rapid
variable {S : Set (Space ι)} {p a : Actual ι}

open Localize

variable {N b : ℕ}

def rates (u : Light Q J) (K : ℕ) := (u.start K).atDepth (Diagram.diagramRate Q.p)

lemma rates_le (u : Light Q J) (K : ℕ) :
    (u.rates K).small = 3^(Diagram.diagramRate Q.p)*Gauge.threshold K := by
  rw [rates,Rates.small_depth];rfl

def Display (τ : Trace Q Unit) (R : Rates) :=
  ∀ q S, ∃ γ : Setup ι, Diagram.diagramRate Q.p≤γ.cutoff ∧
    γ.sym=S ∧ γ.scale=shrink τ q ∧ γ.rates (Diagram.diagramRate Q.p)=R ∧
    Diagram.Accept τ q S γ.cluster ∧ Diagram.Accept τ (Tower.succ q) S γ.cluster

theorem display (e : Diagram.diagramRate Q.p ≤ K) (b : Charted (u.τ j) K) :
    Display (u.τ j) (u.rates K) := fun q S =>
  ⟨u.setup K S j q,e,rfl,rfl,rfl,adjacent b _ _⟩

def scale (τ : Trace Q Unit) (i : ℕ) := shrink τ ((),i)

lemma anti (τ : Trace Q Unit) : Antitone (scale τ) :=
  antitone_nat_of_succ_le (fun i => shrink_next τ ((),i))

lemma scales (u : Light Q J) (h : 0<ε) :
    ∀ᶠ j in cofinite, ∀ q, shrink (u.τ j) q ≤ ε := by
  have e : Tendsto (fun j => (1/10)*(u.τ j).family.T ((),0)) cofinite atTop :=
    u.proper.diverge.const_mul_atTop (by norm_num)
  filter_upwards [(Real.tendsto_exp_neg_atTop_nhds_zero.comp e).eventually_le_const h] with j he
  intro q
  apply (anti (u.τ j) (Nat.zero_le q.2)).trans
  rwa [scale,shrink,neg_mul]

structure Prepared (τ : Trace Q Unit) (R : Rates) (N b : ℕ) : Prop where
  live : Display τ R
  tight : R.small ≤ tolerance N b
  initial : ReadyAt ι R N b (scale τ 0)

def Prepared.gate {τ : Trace Q Unit} {R : Rates} (h : Prepared τ R N b) : Localize.Gate ι N b where
  rates := R
  tight := h.tight
  scale := scale τ
  pos _ := (shrink_pos _ _).le
  anti := anti _
  small := h.initial

theorem prepare (u : Light Q J) (N b : ℕ) (he : 0<ε) :
    ∃ R : Rates, R.small≤ε ∧ ∀ d : ℝ, 0<d → ∀ᶠ j in cofinite,
      Prepared (u.τ j) R N b ∧ ∀ q, shrink (u.τ j) q≤d := by
  obtain ⟨K,hK,k⟩ := Graph.cutoff (Diagram.diagramRate Q.p)
    (lt_min he (tolerance_pos N b))
  obtain ⟨δ,hδ,a⟩ := Localize.threshold ι (u.rates K) N b
  rw [←u.rates_le] at k
  refine ⟨u.rates K,k.trans (min_le_left ..),fun d hd => ?_⟩
  filter_upwards [u.charted K,u.scales hd,u.scales hδ] with j c v f
  exact ⟨⟨display hK c,k.trans (min_le_right ..),a.lower (f _) (shrink_pos _ _).le⟩,v⟩

end Light

end HaefligerThurston.Fourier.Tower
