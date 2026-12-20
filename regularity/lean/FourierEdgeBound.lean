import FourierGraphColorMotion
import FactorRealTransport
import AffinePlotPeriodicAffine
/-!
# Joint estimates and fixed regions for short deck-equivariant maps
-/
noncomputable section
namespace HaefligerThurston.Fourier.Edge
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ} {g h : Lifts ι}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {E U V : Set (Graph.Ω ι)}

def NN (A : ℕ→ℝ) := ∀ r, 0≤A r
def Bound (d : ℝ) (A : ℕ→ℝ) (g : Lifts ι) :=
  ∀ r, torusGauge g r ≤ d*A r

def Fixed (E : Set (Graph.Ω ι)) (g : Lifts ι) :=
  ∀ x, project x∈E → action g x = x

def Margin (ε : ℝ) (E V : Set (Graph.Ω ι)) :=
  ∀ ⦃x y : Space ι⦄, project x∈V → ‖y-x‖≤ε → project y∈E

lemma Bound.one (hd : 0≤d) (ha : NN A) : Bound d A (1:Lifts ι) := by
  intro r
  apply torusGauge_le
  rw [displacement,action_one,sub_self]
  exact (show Rapid.Size (0 : Space ι→Space ι) r 0 from by
    intro z i _
    rw [show (0 : Space ι→Space ι) = fun _ => 0 from rfl,
      iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]).mono le_rfl (mul_nonneg hd (ha _))

lemma Bound.weaken (a : Bound d A g) (hd : 0≤d) (h : A≤B) : Bound d B g :=
  fun r => (a _).trans (mul_le_mul_of_nonneg_left (h r) hd)

lemma Bound.rescale (a : Bound d A g) (ha : NN A) (h : d≤δ) : Bound δ A g :=
  fun _ => (a _).trans (mul_le_mul_of_nonneg_right h (ha _))

lemma Bound.direct (a : Bound d A g) (x : Space ι) : ‖action g x-x‖≤d*A 1 :=
  ((Tame.size g 1 x).value).trans (a 1)

lemma Bound.reverse (a : Bound d A g) (x : Space ι) : ‖action g⁻¹ x-x‖≤d*A 1 := by
  change ‖displacement g⁻¹ x‖≤_
  rw [Tower.inverse_value,norm_neg]
  exact a.direct _

lemma Bound.const (a : Bound d A g) (n : ℕ) : Graph.Controlled d A (fun _:Point n => g) :=
  Gauge.Extension.const (regular g).smooth (fun r => (Tame.size g _).mono le_rfl (a r))

lemma Bound.inv (a : Bound d A g) (ha : NN A) (hd : 0≤d) (hu : d≤1)
    (e : d*A 1≤1/2) : Bound d (fee A) g⁻¹ :=
  ((a.const 0).inverse ha hd hu e).slice (corner 0)

lemma Bound.mul (a : Bound d A g) (c : Bound d B h) (hb : NN B) (hu : d≤1) :
    Bound d (Graph.mulCost A B) (g*h) :=
  ((a.const 0).mul (c.const 0) hb hu).slice (corner 0)

lemma Fixed.one (E : Set (Graph.Ω ι)) : Fixed E 1 := fun _ _ => rfl
lemma Fixed.inv (f : Fixed E g) : Fixed E g⁻¹ := by
  intro x hx
  exact (congrArg (action g⁻¹) (f x hx).symm).trans (action_inv _ _)

lemma Fixed.mul (f : Fixed E g) (q : Fixed E h) : Fixed E (g*h) := by
  intro x hx
  rw [action_mul,Function.comp_apply,q _ hx,f _ hx]

lemma Fixed.down (f : Fixed E g) (h : V⊆E) : Fixed V g := fun _ e => f _ (h e)

lemma Margin.includes (h : Margin ε E V) (he : 0≤ε) : V⊆E := by
  intro x hx
  obtain ⟨y,rfl⟩ := (project_quotient ι).surjective x
  exact h (x:=y) hx (by simpa using he)

lemma paid (C : ℝ) (h : 0<ε) : ∀ᶠ d : ℝ in 𝓝[>] 0, d*C≤ε := by
  have hw : Tendsto (fun d : ℝ => d*C) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const C)
      (s:=Set.Ioi (0:ℝ)) (a:=0))
  exact hw.eventually_le_const h

lemma positive : ∀ᶠ d : ℝ in 𝓝[>] 0, 0<d := self_mem_nhdsWithin
lemma unit : ∀ᶠ d : ℝ in 𝓝[>] 0, d≤1 := by simpa using paid 1 zero_lt_one

lemma small_power : Tendsto (fun d : ℝ => d^18) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.pow 18)
      (s:=Set.Ioi (0:ℝ)) (a:=0))
  exact positive.mono fun _ h => pow_pos h _


end HaefligerThurston.Fourier.Edge
