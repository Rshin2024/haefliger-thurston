import FourierLightPrimary
/-!
# Primary support and derivative estimates for any active source simplex
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Smooth AffinePlot.Sheets Prefix Prefix.Graded Prefix.Torus
open scoped Classical Topology ContDiff
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
    {i r n k K : ℕ} {g : Lifts ι} {ε d : ℝ}

namespace Light
open AffinePlot AffinePlot.Stairs
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {A W T : ℝ} {p m b N : ℕ}


variable {Z : Prefix.Phase.Frame ι} {v : Pass.Solution Z}
    {x : Chain (Space ι) (p+1)}


open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Paired Wall.Tuples.Tensor
open Coords
variable {G : Type} [Group G] {z y : Col I G}

open Graph Localize Prefix.Phase
open scoped Diagram
variable {τ : Trace Q J} {j : J} {D : Localize.Gate ι Q.d b}


variable {f : Fin (n+1)→Actual ι} {F : Model ι (Fin (n+1))}
    {y : Ω ι}

omit [DecidableEq ι] [Nonempty ι] in
lemma fixes (u : Localize.actual F=Gauge.sectionOf f)
    (h : ∀ i, (f i).val y=y) (t : Point n) : (sample F id t).val y=y := by
  change (Localize.actual F).value (Diagram.Bary.ofWeights id t) y = _
  rw [u]
  change Diagram.Torus.center ((Diagram.Bary.ofWeights id t).map (fun i => (f i).val y)) = y
  rw [funext h,Diagram.Bary.map_const,Diagram.Torus.center_point]

omit [DecidableEq ι] [Nonempty ι] in
lemma fixed_same {E : Set (Ω ι)} (u : Localize.actual F=Gauge.sectionOf f)
    (h : ∀ y∈E, ∀ i, (f i).val y=y) :
    Same E (sample F id) (fun _ => (1:Actual ι)) := by
  intro y hy s t
  have ht := fixes u (h y hy) t
  have e : (sample F id t).val.symm y=y := (sample F id t).val.symm_apply_eq.mpr ht.symm
  change (sample F id s).val ((sample F id t).val.symm y)=y
  rw [e,fixes u (h y hy)]

lemma seen (c : Certificate τ j D)
    (v : ∀ i k, τ.Good (j,0) (f i) (f k)) :
    (c.chart 0 ∅).control.ok (Diagram.diagramRate Q.p) (Gauge.sectionOf f) := by
  obtain ⟨W,e,h⟩ := c.ok 0 ∅ (Set.range f)
    (by rintro _ ⟨i,rfl⟩ _ ⟨k,rfl⟩;exact v i k) (fun _ _ => Diagram.scope_empty _)
  exact (c.chart 0 ∅).control.weak (show 0+1≤Diagram.diagramRate Q.p from by
    dsimp only [Diagram.diagramRate];omega)
    ((c.chart 0 ∅).control.section_ok f e (fun i => h ⟨i,rfl⟩))

lemma marked (c : Certificate τ j D)
    (v : ∀ i k, τ.Good (j,0) (f i) (f k))
    (s : ∀ i, ∃ w∈compact ι, (torus ι).ρ w=f i)
    (pn : 0<n) (p : ℕ) :
    Marked (primarySet ι p (tolerance Q.d b)) (D.scale 0) (Gauge.normCost ι D.rates n) n
      (Diagram.orbit _ ((Diagram.Torus.style ι).lift (simplex (List.ofFn f)))) := by
  obtain ⟨g,h,_⟩ := Graph.actual_tight (c.depth 0 ∅) (seen c v) (id : Fin (n+1)→_)
  rw [c.rates,c.level] at h
  obtain ⟨F,u,e⟩ := Graph.render h
  have uu : Localize.actual F=Gauge.sectionOf f := u
  let H := Diagram.Family.point (Diagram.Grid.model (Actual ι)) (Fin (n+1)) 1
  refine ⟨F,H,⟨e,?_,?_⟩,?_⟩
  · have k : normalizeAt (sample H id) = fun _ => (1 : Actual ι) := by
      funext t; exact mul_inv_cancel _
    rw [k]
    exact unit_smooth (D.pos _) (Gauge.norm_nn ι _ n)
  · apply fixed_same uu
    intro y hy i
    obtain ⟨x,rfl⟩ := (project_quotient ι).surjective y
    exact silent (s i) hy
  · have a : Localize.actual H = Diagram.Family.point (Graph.act ι) (Fin (n+1)) 1 := by
      apply Diagram.Family.ext <;> rfl
    rw [Diagram.Grid.mark,AddMonoidHom.sub_apply,←show Localize.actual H =
      (Diagram.Grid.inclusion (Graph.act ι)).send H from rfl,a,constant_term _ _
        (by rw [Graph.whole,Diagram.whole,List.length_ofFn];omega),sub_zero,u,
      Diagram.Family.pull_id,Gauge.sectionOf,Diagram.trace_pull,induced_simplex,
      Graph.whole,Diagram.whole,List.map_ofFn,Function.comp_id]
    rfl

end Light

end HaefligerThurston.Fourier.Tower
