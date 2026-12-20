import FourierGaugeControl
import DiagramBounded
/-!
# One choice of all constants for the entire tower diagram
-/
noncomputable section
namespace HaefligerThurston.Fourier.Gauge
open Rapid AffinePlot AffinePlot.Sheets Smooth Prefix Prefix.Torus Prefix.Phase
open scoped Topology ContDiff NNReal Classical

variable {ι X Y : Type} [Fintype ι] {n m k j r K : ℕ}
  {a b c d ε : ℝ} {A B : ℕ → ℝ} {g h f v : Lifts ι}
  {S : Set (Space ι)} {R T : Rates} {γ : Setup ι} {p q u v' : Actual ι}

open Tower
variable {J : Type} [DecidableEq ι] [Nonempty ι]
  {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
  {z : Row J} {τ : Trace Q J}


def Charted (τ : Trace Q J) (K : ℕ) :=
  ∀ j, Budget (2^Q.D*Q.p) (threshold K) (τ.seed j).T₀

def shrink (τ : Trace Q J) (z : Row J) := Real.exp (-(1/10)*τ.family.T z)
lemma shrink_pos (τ : Trace Q J) (z : Row J) : 0<shrink τ z := Real.exp_pos _
lemma shrink_small (τ : Trace Q J) (z : Row J) : shrink τ z ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith [τ.family.pos z])

lemma shrink_next (τ : Trace Q J) (z : Row J) : shrink τ (Tower.succ z) ≤ shrink τ z := by
  rw [shrink,shrink,τ.family.scale,Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_right t.grow.le (τ.family.pos z).le]

def peak (τ : Trace Q J) (r : ℕ) := (τ.bounded r).choose
def diameter (τ : Trace Q J) (r : ℕ) := (τ.motion.uniform r).choose
def variationBound (τ : Trace Q J) (r : ℕ) :=
  (r.factorial:ℝ)*(peak τ r+1)^r * diameter τ r

lemma peak_one (τ : Trace Q J) (r : ℕ) : 1≤peak τ r := (τ.bounded r).choose_spec.1
lemma diameter_one (τ : Trace Q J) (r : ℕ) : 1≤diameter τ r := (τ.motion.uniform r).choose_spec.1

def start (τ : Trace Q J) (K : ℕ) : Rates where
  small := threshold K
  high := peak τ
  pair := variationBound τ
  joint _ _ := 0
  nn := (threshold_pos _).le
  ha r := zero_le_one.trans (peak_one τ r)
  pa r := by
    have m := diameter_one τ r
    have a := peak_one τ r
    unfold variationBound;positivity
  ja _ _ := le_rfl

def setup (τ : Trace Q J) (K : ℕ) (S : Set (Space ι)) (q : Row J) : Setup ι where
  cutoff := K
  sym := S
  initial := start τ K
  small := le_rfl
  scale := shrink τ q
  nonneg := (shrink_pos _ _).le
  unit := shrink_small _ _

lemma acts (u : Charted τ K) (e : τ.Born z (Mix.pick p)) (a : (torus ι).ρ (Mix.pick p)=p)
    (h : p∈Scope.group S) : Actor S (start τ K) (Mix.pick p) := by
  obtain ⟨v,hv,hv'⟩ := h
  have hb : Budget (2^Q.D*Q.p) (threshold K) (τ.family.clock.first z.1) := by
    change Budget _ _ ((τ.path _).tower.T 0)
    rw [(τ.path z.1).first];exact u _
  exact ⟨τ.motion.low_actor (threshold_pos _) hb e,
    fun r => ((τ.bounded r).choose_spec.2 z _ e).1,
    (torus ι).same_sym (a.trans hv.symm) hv'⟩

lemma pair_ok (u : Charted τ K) {y : Row J} (a : τ.Good z p q) (h : shrink τ z ≤ shrink τ y)
    (b : p∈Scope.group S) (c : q∈Scope.group S) :
    Pair S (start τ K) (shrink τ y) p q := by
  refine ⟨acts u a.left a.projects.1 b,acts u a.right a.projects.2 c,a.projects,?_⟩
  intro r
  have hl := (τ.motion.uniform r).choose_spec.2 z _ a.close
  have hh := ((τ.bounded r).choose_spec.2 z _ a.right).1
  have hd := zero_le_one.trans (diameter_one τ r)
  have hp := (peak_one τ r)
  have hv := hl.trans (mul_le_mul_of_nonneg_left h hd)
  rw [Tower.relative]
  exact resize (Tower.composition ((Tame.size _ r).mono le_rfl hv)
    ((Tame.size _ r).mono le_rfl hh)) le_rfl
      (le_of_eq (by change _ = _ * variationBound τ r;unfold variationBound peak diameter;ring))

lemma allow (u : Charted τ K) {y : Row J} (h : shrink τ z ≤ shrink τ y) (S : Set (Space ι)) :
    Diagram.Accept τ z S (setup τ K S y).cluster := by
  intro W w e
  exact ⟨W,fun _ _ ha _ hb => pair_ok u (w _ ha _ hb) h (e _ ha) (e _ hb),Set.Subset.rfl⟩

theorem adjacent (u : Charted τ K) (z : Row J) (S : Set (Space ι)) :
    Diagram.Accept τ z S (setup τ K S z).cluster ∧
    Diagram.Accept τ (Tower.succ z) S (setup τ K S z).cluster :=
  ⟨allow u le_rfl S,allow u (shrink_next ..) S⟩

end HaefligerThurston.Fourier.Gauge
