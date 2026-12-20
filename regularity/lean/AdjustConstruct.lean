import AdjustCase

/-! Provenance of every assigned frequency after cutting; cuts
alone preserve visibility. -/
noncomputable section
namespace HaefligerThurston.Sheets.Adjust
open Smooth Fourier Fourier.Graph Fourier.Graph.Color AffinePlot
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι I J X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A B : ℕ → ℝ} {d δ ε : ℝ}  {R : Gauge.Rates}
    open Fourier.Tower Filter
open scoped Topology
variable [DecidableEq ι] [Nonempty ι] {b₀ : Bootstrap.Parameters}
    {O : Round.Plan ι b₀} {τ : Trace O J} {ν : J}

variable {x : Normal (Actual ι)} {D : Gate ι O.d t}

namespace Case
variable (c : Certificate τ ν D) (e : Diagram.BoundsInLimit (τ.path ν) x)

lemma all_indices (u : List ι) :
    ∀ i, (Control.sequence (Diagram.beginAt e) u).keep i ∧
      ComesFrom τ ν ((Control.sequence (Diagram.beginAt e) u).stage i)
        (((c.control e).series u).label i) := by
  induction u with
  | nil =>
    intro i
    constructor
    · trivial
    · change ComesFrom τ ν ((Diagram.ladder (τ.path ν)).time i) (tags τ ν i)
      cases i with
      | level n i => exact Or.inl ⟨i,rfl⟩
      | shift n i => exact Or.inr ⟨i,rfl⟩
  | cons z l ih => exact fun i => ih i.2

lemma typed (w : Light.ExactInput D m x) (h : 0<O.d) :
    Light.Input D m x := by
  apply w.relax
  rintro _ ⟨F,a,b,rfl⟩
  let G := Diagram.Family.point (Diagram.Grid.model (Actual ι)) (Fin (O.d+1)) 1
  refine ⟨F,G,⟨a,?_,b⟩,?_⟩
  · have t : normalizeAt (sample G id) = fun _ => (1:Actual ι) := by
      funext; exact mul_inv_cancel _
    rw [t]
    exact unit_smooth (D.pos 0) (Localize.positive ι D.rates O.d 0)
  · have a : Localize.actual G = Diagram.Family.point (Graph.act ι) (Fin (O.d+1)) 1 := by
      apply Diagram.Family.ext <;> rfl
    rw [Diagram.Grid.mark,AddMonoidHom.sub_apply,←show Localize.actual G =
      (Diagram.Grid.inclusion (Graph.act ι)).send G from rfl,a,constant_term _ _
        (by rw [Graph.whole,Diagram.whole,List.length_ofFn];omega),sub_zero]
    rfl

include c e in
theorem build (w : Light.ExactInput D m x) (h : 0<O.d)
    (u : required ι O.d ≤ t) (a : D.rates = R)
    (f : ∀ i, D.scale i = Gauge.shrink τ (ν,i)) :
    Nonempty (Case τ ν t R m x) := by
  let s := c.all e (typed w h) ((enough ..).trans u)
  obtain ⟨b⟩ := built s w h u
  have v := all_indices c e (Localize.coordinates ι)
  exact ⟨D,a,f,s,fun i => (v i).1,fun i => (v i).2,w,b⟩

end Case
end HaefligerThurston.Sheets.Adjust
