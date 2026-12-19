import PathsRootFrame

/-!
# Uniform arrays of arbitrary eligible horizontal labels

Different outer indices may have unrelated object sets. The only
finiteness condition for a selected family is that it uses each
outer-stage pair only finitely often. This is verified for the
actual initial support separately.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Fourier Fourier.Tower Smooth Sheets Filter Real
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a : ℕ} {R : Gauge.Rates}

structure Packet (τ : Trace Q J) (L : Tower.Levels τ.family)
    (t : ℕ) (R : Gauge.Rates) (m a : ℕ) (I : Type) where
  outer : I → J
  input : I → Normal (Actual ι)
  run : ∀ i, Run τ L (outer i) t R m a (input i)
  key : ∀ i, (run i).Key
  certified : ∀ i, (run i).Eligible (key i)
  proper : Tendsto (fun i => (outer i,(run i).level (key i))) cofinite cofinite

namespace Packet
variable (P : Packet τ L t R m a I)

def stage (i : I) := (P.run i).level (P.key i)
def coord (i : I) : Row J := (P.outer i,P.stage i)
def label (i : I) := (P.run i).label (P.key i)
def axisSpace (i : I) := (P.run i).subspace (P.key i)
def compression (i : I) := (P.run i).compress (P.key i)
def gate (i : I) := (P.run i).source.gate

def weight : ThinArray.Weight I := (Weight.weight L (growth Q)).pull P.coord P.proper

def low (i : I) := (P.run i).low (P.key i)
def high (i : I) := (P.run i).high (P.key i)
def constant (Q : Round.Plan ι b) := Weight.factor b^(2*Run.Slot.windowSize Q.d)

lemma low_pos (i : I) : 0<P.low i := L.positive _
lemma high_le (i : I) : P.high i ≤ constant Q * P.low i := (P.run i).comparable _

lemma low_le (i : I) : P.low i ≤ L.weight.val (P.coord i) :=
  L.monotone (growth Q) (P.outer i) (Nat.sub_le _ _)

lemma top_le (i : I) : L.weight.val (P.coord i) ≤ P.high i :=
  L.monotone (growth Q) (P.outer i) (Nat.le_add_right _ _)

lemma constant_pos (Q : Round.Plan ι b) : 0 < constant Q := pow_pos (Weight.factor_pos (growth Q)) _

lemma dominates : Assembly.Rates.Dominates P.low P.weight.val := by
  intro M hM
  have v := constant_pos Q
  filter_upwards [P.proper.eventually (Weight.dominates L (growth Q) (constant Q*M)
    (mul_pos v hM))] with i hi
  have a := hi.trans ((P.top_le i).trans (P.high_le i))
  rw [mul_assoc] at a
  exact le_of_mul_le_mul_left a v

def witness : ThinArray.Witness P.weight :=
  ⟨P.low,fun i => (P.low_pos i).le,P.dominates⟩

lemma moderate : Rapid.Moderate P.witness.val
    (fun i => ‖(P.compression i).symm.toContinuousLinearMap‖) := by
  refine ⟨fun _ => norm_nonneg _,1,constant Q,zero_le_one,(constant_pos _).le,fun i => ?_⟩
  rw [one_mul]
  exact (P.certified i).contraction.2.1.trans (exp_le_exp.mpr (P.high_le i))

def axis (i : I) : Fourier.Slot.Axis ι := (P.certified i).axis

def chart (i : I) : Fourier.Slot.Chart ι Q.d t where
  label := P.label i
  cuts := (P.run i).label_cuts _
  axis := P.axis i
  line := (P.certified i).permitted (P.certified i).axis_mem
  step := t
  depth := le_rfl

def frame : Spectral.Compression P.witness P.chart where
  map := P.compression
  preserves i := (P.certified i).preserves
  direct i := (P.certified i).contraction.1
  inverse := P.moderate
  narrow i z := (P.certified i).narrow _ (P.certified i).axis_mem z

def scale (i : I) := (P.gate i).bound (P.stage i) t
def envelope (ι : Type) [Fintype ι] (p t : ℕ) (R : Gauge.Rates) := Localize.envelope ι R p t

lemma rates (i : I) : (P.gate i).rates=R := (P.run i).source.rates

lemma rapid : Assembly.Rates.Rapid P.witness.val P.scale := by
  have a := Fourier.Slot.witness (K:=P.chart) (W:=P.witness) (τ:=τ) (q:=P.coord)
    L 0 P.low_le 18 (by decide) P.proper
  have e : P.scale = fun i => Gauge.shrink τ ((P.coord i).1,(P.coord i).2-(P.chart i).step-0)
      ^ ((18:ℕ):ℝ)⁻¹ := by
    funext i
    rw [scale,Localize.Gate.bound,gate,(P.run i).source.scale,Adjust.root]
    norm_num
    rfl
  rw [e]
  exact a

def Small := ∀ i, (P.gate i).scale 0 ≤ Fourier.Slot.allowance ι Q.d (envelope ι Q.d t R)

theorem reading {n : ℕ} (d : P.Small)
    (F : I → Graph.Color.Palette ι (Set ι) (Fin (n+1)))
    (h : ∀ i, Graph.Color.Fits (P.gate i) (P.stage i) t (P.label i) (F i)) :
    Nonempty (Spectral.Reading P.frame P.scale (envelope ι Q.d t R) F) :=
  Spectral.charted P.frame P.gate P.rates P.stage d P.rapid h

end Packet
end HaefligerThurston.Paths
