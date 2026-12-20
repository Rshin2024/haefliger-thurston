import FourierLightOriginal
/-!
# Exact unpaired primary-wall terms and literal identity exterior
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


def Resident (E : Set (Ω ι)) (d : ℝ) (A : ℕ→ℝ) (n : ℕ) (z : Graph.Chains ι) :=
  ∃ F : Graph.Model ι (Fin (n+1)),
    Graph.Smooth d A (Graph.normalizeAt (Graph.sample F id)) ∧
    Graph.Same E (Graph.sample F id) (fun _ => 1) ∧
    z = Diagram.trace (Localize.actual F) (Refinement.Tuples.simplex (Graph.whole n))

def occupant (D : Localize.Gate ι n b) :=
  Resident (primarySet ι n (tolerance n b)) (D.scale 0) (D.high 0) n

def ExactInput (D : Localize.Gate ι n b) (m : ℕ) (w : Normal (Actual ι)) :=
  Terms (occupant D) m (Diagram.orbit _ ((Diagram.Torus.style ι).lift w))

lemma resident {f : Fin (n+1)→Actual ι} (c : Certificate τ j D)
    (v : ∀ i k, τ.Good (j,0) (f i) (f k))
    (s : ∀ i, ∃ w∈compact ι, (torus ι).ρ w=f i)
    (p : ℕ) :
    Resident (primarySet ι p (tolerance Q.d b)) (D.scale 0) (Gauge.normCost ι D.rates n) n
      (Diagram.orbit _ ((Diagram.Torus.style ι).lift (Tuples.simplex (List.ofFn f)))) := by
  obtain ⟨g,h,_⟩ := Graph.actual_tight (c.depth 0 ∅) (seen c v) (id : Fin (n+1)→_)
  rw [c.rates,c.level] at h
  obtain ⟨F,u,e⟩ := Graph.render h
  refine ⟨F,e,fixed_same (f:=f) u ?_,?_⟩
  · intro y hy i
    obtain ⟨x,rfl⟩ := (project_quotient ι).surjective y
    exact silent (s i) hy
  · rw [Localize.actual,u,Diagram.Family.pull_id,Gauge.sectionOf,Diagram.trace_pull,
      induced_simplex,Graph.whole,Diagram.whole,List.map_ofFn,Function.comp_id]
    rfl

variable {Y : Col Unit (Actual ι)}

lemma exact_letter (c : Certificate τ j D) (v : τ.Valid (j,0) Y)
    (f : Terms (Seed.centered (compact ι) Q.d) k Y)
    (e : Terms (Seed.centered U Q.d) m Y) :
    Terms (occupant D) m (affine ι Y) := by
  rw [←mul_one m]
  apply active_map (Seed.centered.pure _ _) e
  intro q hq _
  obtain ⟨l,hl,h₁,h₂,e⟩ := term_at (Seed.centered.pure _ _) f hq
  have f := (recognized e).2
  have he : (l.map (torus ι).ρ).length=Q.d+1 := by rw [List.length_map,hl]
  obtain ⟨r,hr⟩ := Gauge.list_of_length he
  have a (i) : r i∈l.map (torus ι).ρ := by rw [hr];exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have b (i) : r i∈q.2.val := f.symm ▸ a i
  obtain ⟨F,g,A,w⟩ := resident c (f:=r) (fun i k => v _ hq _ (b i) _ (b k))
    (fun i => centered_local hl h₁ h₂ (a i)) Q.d
  rw [e,singleton,hr]
  exact .single ⟨F,smooth_weaken g (D.pos _) le_rfl (Localize.starts (by omega))
    (Localize.positive ι D.rates Q.d 0),A,w⟩

lemma exact_source {w : Normal (Actual ι)}
    (c : Certificate τ j D)
    (p : Supported w Q.d) (h : (τ.seed j).start.payload=Seed.frame Y m)
    (e : classes (Seed.attach _ w)=classes Y) (a : Terms (Seed.centered U Q.d) m Y) :
    ExactInput D m w := by
  have u : τ.frame (j,0)=Seed.frame Y m := by
    change ((τ.path j).stage 0).payload=_
    rw [(τ.path j).start,h]
  have b := τ.valid_chain (j,0)
  rw [u] at b
  obtain ⟨k,hk⟩ := p.classified a e
  rw [ExactInput,←affine_map e]
  exact exact_letter c b hk a

lemma exact_input {w : Normal (Actual ι)}
    (c : Certificate τ j D) (p : Supported w Q.d)
    (h : ∃ y, (τ.seed j).start=Seed.stage Q y m ∧
      classes (Seed.attach _ w)=classes y ∧ Terms (Seed.centered U Q.d) m y) :
    ExactInput D m w := by
  obtain ⟨y,a,e,f⟩ := h
  exact exact_source c p (by rw [a];rfl) e f

variable {R : Gauge.Rates} {w : Normal (Actual ι)} {l : ℕ→ℕ} {z : ℕ→Normal (Actual ι)}

theorem Result.resident {j : ℕ} (a : Result v x W v.plan.d b j R d)
    (hd : v.plan.d=p+1) :
    ExactInput a.prepared.gate a.input.origin.m a.input.origin.x := by
  have u := a.input.origin.support
  rw [←hd] at u
  exact exact_input a.prepared.certificate u a.input.entry.initial

theorem exact_initial (e : Seed.Result v l z m) (j : ℕ)
    (p : Supported (z j) v.plan.d)
    (h : Prepared (e.input.entry j).trace R v.plan.d b) :
    ExactInput h.gate m (z j) :=
  exact_input (at_entry e j h) p (e.input.entry j).initial

end Light

end HaefligerThurston.Fourier.Tower
