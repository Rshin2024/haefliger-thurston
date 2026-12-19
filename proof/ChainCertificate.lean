import ChainActive

/-! Local estimates on two adjacent levels may come from any common
analytic chart. All further steps use only its stated tests. -/
noncomputable section
namespace HaefligerThurston.Localize
open Smooth Fourier Fourier.Tower Fourier.Tower.Round Wall
open Refinement Refinement.Tuples Finsupp Telescope
open scoped Diagram Classical RealInnerProductSpace
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n m k p t a r : ℕ} {b : Bootstrap.Parameters} {Q : Plan ι b} {τ : Trace Q J} {ν : J}
    {D : Gate ι Q.d t} {V : Set (Space ι)}

structure Certificate (τ : Trace Q J) (ν : J) (D : Gate ι Q.d t) where
  chart : ℕ → Set (Space ι) → Gauge.Setup ι
  depth : ∀ n V, Diagram.diagramRate Q.p ≤ (chart n V).cutoff
  sym : ∀ n V, (chart n V).sym = V
  level : ∀ n V, (chart n V).scale = D.scale n
  rates : ∀ n V, (chart n V).rates (Diagram.diagramRate Q.p) = D.rates
  ok : ∀ n V, Diagram.Accept τ (ν,n) V (chart n V).cluster
  after : ∀ n V, Diagram.Accept τ (ν,n+1) V (chart n V).cluster

namespace Certificate
variable (c : Certificate τ ν D)

def budget (n : ℕ) (V : Set (Space ι)) (k : ℕ) (S : Set I) :=
  (c.chart n V).control.result S (Diagram.bound τ (ν,k)) Q.p

lemma typed {x : I →₀ Gauge.Tag ι} {S : Set I}
    (u : c.budget n V k S x) :
    Terms (fun w => ∃ i m y, (i∈S ∧ D.moves n V m y) ∧ w=single i y)
      (Gauge.cost τ (ν,k)) x := by
  apply u.relax
  rintro _ ⟨i,z,hi,⟨X,F,_,m,v,_,⟨l,h,_,rfl⟩,rfl⟩,rfl⟩
  have a := c.rates n V
  have e := certify (c.depth n V) (show ((c.chart n V).rates (Diagram.diagramRate Q.p)).small ≤ tolerance Q.d t by rw [a];exact D.tight) v h
  rw [c.sym,c.rates,c.level] at e
  exact ⟨i,m,_,⟨hi,e⟩,rfl⟩

lemma exact_input {x : I →₀ Gauge.Tag ι} {S : Set I} {h : I → ℕ}
    (u : c.budget n V k S x) (g : x ∈ graded (Diagram.shape (Graph.act ι)) h m)
    (e : x ∈ low (Gauge.Tag ι) h r) :
    Terms (Cut.entry h (fun i d z => h i<r ∧ i∈S ∧ D.moves n V d z) m)
      (Gauge.cost τ (ν,k)) x :=
  Homogeneous.exact_terms (Paths.Plots.alphabet _) (fun _ _ _ w => Actor.grade w.2) g e
    (c.typed u)

lemma retained {x : I →₀ Gauge.Tag ι} {S : Set I}
    (u : c.budget n V k S x) : ∀ i∈x.support, i∈S := by
  apply (Cut.over_iff (P:=fun i => i∈S)).mp
  apply u.mem
  rintro _ ⟨i,z,hi,_,rfl⟩
  apply Cut.over_one
  exact hi

end Certificate
end HaefligerThurston.Localize
