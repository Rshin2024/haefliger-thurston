import AssemblyScale
import AssemblySmooth

/-!
# Smoothness on the actual separated address strips

The input maps are the displacements after slotwise conjugation and
extension. Derivatives of the chart and inverse enter through a cost
bound at each fixed order. The copied majorant is indexed by original
slots and can be used for arbitrarily many copies.
-/

namespace HaefligerThurston.Assembly.Address
noncomputable section

open Rates Smooth Real
open scoped ContDiff

variable {S : Type} {I : S → Type} {a : ∀ s, Addresses (I s)}
  {A : All I → ℝ} {R : Phases a} {L : S → ℝ}

abbrev Nodes (R : Phases a) := Copies (Phases.len R)

def row (u : Nodes R) := u.source.1

def weight (R : Phases a) (A : All I → ℝ) (u : Nodes R) := A u.source

/-- The inverse of the rapidly increasing first-coordinate chart. -/
structure Compression (L : S → ℝ) where
  D : S → ℝ
  inv : ℝ → ℝ
  injective : Function.Injective inv
  range : ∀ x, |inv x| ≤ 1

namespace Compression

variable (c : Compression L)

def chart (o : S) (x : ℝ) := exp (-L o) * c.inv (exp (-c.D o) * x)

lemma one_to_one (o : S) : Function.Injective (c.chart o) := by
  intro x y e
  exact mul_left_cancel₀ (exp_ne_zero _) (c.injective (mul_left_cancel₀ (exp_ne_zero _) e))

lemma narrow (o : S) (x : ℝ) : |c.chart o x| ≤ exp (-L o) := by
  rw [chart,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (exp_pos _).le (c.range _)

variable {E : Type} (axis : E → ℝ) (R : Phases a)

def domain (u : Nodes R) : Set E := axis ⁻¹' (c.chart (row u) '' R.strip u)

theorem separated : separate row (c.domain axis R) := by
  intro i j e ne
  have h := R.chart_disjoint c.chart c.one_to_one i j e ne
  exact Set.disjoint_left.mpr fun _ hi hj => Set.disjoint_left.mp h hi hj

theorem support {u : Nodes R → E → E} [NormedAddCommGroup E]
    (h : inside (c.domain axis R) u) (o : S) :
    Function.support (total row u o) ⊆ {x | |axis x| ≤ exp (-L o)} := by
  apply Smooth.supported h
  intro i e x hx
  obtain ⟨v,_,ev⟩ := hx
  change |axis x| ≤ exp (-L o)
  rw [← ev,e]
  exact c.narrow _ _

end Compression

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Estimates (R : Phases a) (A : All I → ℝ) (u : Nodes R → E → E) where
  smooth : ∀ i, ContDiff ℝ ∞ (u i)
  original : ℕ → All I → ℝ
  nonnegative : ∀ k i, 0 ≤ original k i
  small : ∀ k, Rapid A (original k)
  loss : ℕ → Nodes R → ℝ
  cost : ∀ k, Cost (weight R A) (loss k)
  bound : ∀ k i x, ‖iteratedFDeriv ℝ k (u i) x‖ ≤ loss k i * original k i.source

namespace Estimates

variable {u : Nodes R → E → E}

def uniform (e : Estimates R A u) : Uniform (weight R A) u := by
  choose c d hc hd bounds using e.cost
  refine Uniform.of_cost e.smooth (fun k i => e.original k i.source)
    (fun k => (e.small k).copy Copies.source) c d hc hd ?_
  intro k i x
  exact (e.bound k i x).trans (mul_le_mul_of_nonneg_right (bounds k i) (e.nonnegative _ _))

end Estimates

variable {u v : Nodes R → E → E}

theorem pack [CompleteSpace E] (h : Controlled a A) (lower : ∀ i : All I, L i.1 ≤ A i)
    (c : Compression L) (axis : E → ℝ) (f : Estimates R A u) (g : Estimates R A v)
    (hu : inside (c.domain axis R) u) (hv : inside (c.domain axis R) v)
    (left : ∀ i, Function.LeftInverse (act (u i)) (act (v i)))
    (right : ∀ i, Function.LeftInverse (act (v i)) (act (u i))) :
    Nonempty (Uniform L (total row u)) ∧ Nonempty (Uniform L (total row v)) ∧
    ∀ o, ContDiff ℝ ∞ (act (total row u o)) ∧ ContDiff ℝ ∞ (act (total row v o)) ∧
      Function.LeftInverse (act (total row u o)) (act (total row v o)) ∧
      Function.LeftInverse (act (total row v o)) (act (total row u o)) ∧
      Function.support (total row u o) ⊆ {x | |axis x| ≤ exp (-L o)} ∧
      Function.support (total row v o) ⊆ {x | |axis x| ≤ exp (-L o)} := by
  have gr : Growth row (weight R A) := (h.multiplicity R).2
  have b : ∀ i, L (row i) ≤ weight R A i := fun i => lower i.source
  obtain ⟨x,y,w⟩ := diffeomorphisms gr (fun i => h.positive i.source) b
    f.uniform g.uniform (c.separated axis R) hu hv left right
  refine ⟨x,y,fun o => ?_⟩
  obtain ⟨sx,sy,l,r⟩ := w o
  exact ⟨sx,sy,l,r,c.support axis R hu o,c.support axis R hv o⟩

end
end HaefligerThurston.Assembly.Address
