import FourierLightSeries
/-!
# Uniform rapidity after a bounded shift of stage and derivative budget
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Smooth AffinePlot.Sheets Prefix Prefix.Graded Prefix.Torus
open scoped Classical Topology ContDiff
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
    {i r n k K : ℕ} {g : Lifts ι} {ε d : ℝ}

namespace Light
open Assembly.Rates
variable {f : Family J t} {τ : Trace Q J} {u v : I→Row J} {P : I→ℝ}
    {a : ThinArray.Weight I} {w : ThinArray.Witness a}

lemma time_compare (f : Family J t) {x y : Row J} (e : x.1=y.1) (h : x.2≤y.2+k) :
    f.T x≤t.κ^k*f.T y := by
  rw [f.time,f.time,Clock.T,Clock.T,e]
  change t.κ^x.2*f.clock.first y.1 ≤ _
  rw [←mul_assoc]
  change _ ≤ t.κ^k*t.κ^y.2*_
  rw [←pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ t.grow.le (by omega))
    (zero_le_one.trans (f.clock.unit _))

lemma earlier (h : Dominates (f.T ∘ u) P)
    (e : ∀ i, (u i).1=(v i).1) (a : ∀ i, (u i).2 ≤ (v i).2+k) :
    Dominates (f.T ∘ v) P := by
  intro M hm
  have hk := pow_pos t.κpos k
  filter_upwards [h (t.κ^k*M) (by positivity)] with i hi
  have hb := hi.trans (time_compare f (e i) (a i))
  rw [mul_assoc] at hb
  exact le_of_mul_le_mul_left hb hk

def prior (k : ℕ) (x : Row J) := (x.1,x.2-k)

lemma prior_dominates (h : Dominates (f.T ∘ u) P) (k : ℕ) :
    Dominates (f.T ∘ (prior k ∘ u)) P :=
  earlier (k:=k) h (fun _ => rfl) (fun i => by simp only [prior,Function.comp_apply];omega)

lemma rapid (h : Dominates (τ.family.T ∘ u) P) (k : ℕ) :
    Assembly.Rates.Rapid P (fun i => Gauge.shrink τ (prior k (u i))) := by
  intro M hm
  apply Assembly.Rates.eventual zero_le_one
  filter_upwards [prior_dominates h k (10*M) (by positivity)] with i hi
  change 10*M*P i ≤ τ.family.T (prior k (u i)) at hi
  rw [Gauge.shrink,one_mul,exp_le_exp];linarith

lemma extend {A : ℕ→ℝ} {x : I→AffinePlot.Point n→Space ι→Space ι}
    (h : Dominates (τ.family.T ∘ u) w.val) (b : ∀ r, 0≤A r)
    (e : ∀ i, Gauge.Extension (Gauge.shrink τ (prior k (u i))) A (x i)) :
    ThinArray.Extension w x := Gauge.extend (prior_dominates h k) b e

lemma witness (τ : Trace Q J) (L : Levels τ.family) (k : ℕ) :
    Assembly.Rates.Rapid L.witness.val (fun i => Gauge.shrink τ (prior k i)) :=
  rapid (u:=id) L.witness_gap k

end Light

end HaefligerThurston.Fourier.Tower
