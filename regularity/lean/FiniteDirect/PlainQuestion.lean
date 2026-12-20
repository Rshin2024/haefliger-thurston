import FiniteDirect.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Haefliger–Thurston connectivity at finite regularity

The positive integer r is fixed by `FiniteDirect.Regularity`. The only
inputs to this statement are that parameter and Mathlib. A germ is a
local diffeomorphism of Euclidean n-space of class Cʳ, with inverse of
class Cʳ. The topology on arrows is the quotient of the disjoint union
of chart domains. The realization glues faces only.

The derivative maps the germ realization to BGL(n, ℝ). A point of the
fiber used here consists of a point in the germ realization and a path
from its derivative image to the unique vertex of the linear realization.

For positive codimension n, the range considered here is connectivity
through n + 1 at every basepoint. The case n = 1 and r = 2 asks for a
2-connected fiber. Degree zero includes path connectedness.
-/
noncomputable section
namespace PlainFiniteHaefliger
open scoped Topology ContDiff unitInterval

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Matrix (n : ℕ) := E n →L[ℝ] E n
abbrev V (k : ℕ) := Fin (k+1)
abbrev Δ (k : ℕ) := ↥(stdSimplex ℝ (V k))

variable [FiniteDirect.Regularity] {n k : ℕ}

/- Disjoint union of the chart domains, then quotient by equality of germs. -/
abbrev Chart (n : ℕ) := {f : OpenPartialHomeomorph (E n) (E n) //
  ContDiffOn ℝ FiniteDirect.order f f.source ∧ ContDiffOn ℝ FiniteDirect.order f.symm f.target}

abbrev Sample (n : ℕ) := Σ f : Chart n, ↥f.val.source

/-- Same source and identical on a neighborhood of that source. -/
def same (a b : Sample n) : Prop :=
  a.2.val = b.2.val ∧ a.1.val =ᶠ[𝓝 a.2.val] b.1.val

abbrev Arrow (n : ℕ) := Quot (@same _ n)

def germ (f : Chart n) (x : E n) (h : x ∈ f.val.source) : Arrow n :=
  Quot.mk _ ⟨f,x,h⟩

def source : Arrow n → E n :=
  Quot.lift (fun a : Sample n => a.2.val) (fun _ _ h => h.1)

def target : Arrow n → E n :=
  Quot.lift (fun a : Sample n => a.1.val a.2.val)
    (fun _ b h => h.2.eq_of_nhds.trans (congrArg b.1.val h.1))

def derivative : Arrow n → Matrix n :=
  Quot.lift (fun a : Sample n => fderiv ℝ a.1.val a.2.val)
    (fun _ b h => h.2.fderiv_eq.trans (congrArg (fderiv ℝ b.1.val) h.1))

def trivial (n : ℕ) : Chart n :=
  ⟨OpenPartialHomeomorph.refl _,contDiffOn_id,contDiffOn_id⟩

def identity (x : E n) : Arrow n := germ (trivial n) x (Set.mem_univ _)

def thenMap (f g : Chart n) : Chart n :=
  ⟨f.val.trans g.val,g.property.1.comp_inter f.property.1,
    f.property.2.comp_inter g.property.2⟩

/-- The composite of a followed by b is c. -/
def Composite (a b c : Arrow n) : Prop :=
  ∃ (f g : Chart n) (x : E n) (h : x ∈ f.val.source) (j : f.val x ∈ g.val.source),
    a = germ f x h ∧ b = germ g (f.val x) j ∧ c = germ (thenMap f g) x ⟨h,j⟩

/- Every string is displayed with its composites and inverses. All spaces
of strings have the subspace topology from the finite products shown. -/
abbrev GermNerve (n k : ℕ) :=
  {p : (V k → E n) × (V k → V k → Arrow n) //
    (∀ i j, source (p.2 i j) = p.1 i ∧ target (p.2 i j) = p.1 j) ∧
    (∀ i, p.2 i i = identity (p.1 i)) ∧
    ∀ i j l, Composite (p.2 i j) (p.2 j l) (p.2 i l)}

/-- The one-object nerve of GL(n,ℝ). The equations force A j i
to be the two-sided inverse of A i j. -/
abbrev LinearNerve (n k : ℕ) := {A : V k → V k → Matrix n //
  (∀ i, A i i = 1) ∧ ∀ i j l, A i l = A j l * A i j}

def germFace (n k : ℕ) (i : V (k+1)) (p : GermNerve n (k+1)) : GermNerve n k :=
  let u := i.succAbove
  ⟨(p.val.1 ∘ u,fun j l => p.val.2 (u j) (u l)),fun _ _ => p.property.1 _ _,
    fun _ => p.property.2.1 _,fun _ _ _ => p.property.2.2 _ _ _⟩

def linearFace (n k : ℕ) (i : V (k+1)) (p : LinearNerve n (k+1)) : LinearNerve n k :=
  ⟨fun j l => p.val (i.succAbove j) (i.succAbove l),
    fun _ => p.property.1 _,fun _ _ _ => p.property.2 _ _ _⟩

def differentiate (p : GermNerve n k) : LinearNerve n k := by
  refine ⟨fun i j => derivative (p.val.2 i j),?_,?_⟩
  · intro i
    dsimp only
    rw [p.property.2.1 i]
    exact fderiv_id
  intro i j l
  obtain ⟨f,g,x,h,e,a,b,c⟩ := p.property.2.2 i j l
  dsimp only
  rw [a,b,c]
  exact fderiv_comp x
    ((g.property.1.differentiableOn (by simp)).differentiableAt (g.val.open_source.mem_nhds e))
    ((f.property.1.differentiableOn (by simp)).differentiableAt (f.val.open_source.mem_nhds h))

/- Fat realization with its quotient topology. Insert zero weight
at vertex i on the left and delete vertex i on the right. -/
abbrev Pieces (N : ℕ → Type) := Σ k : ℕ, Δ k × N k

inductive Face {N : ℕ → Type} (d : ∀ k, V (k+1) → N (k+1) → N k) :
    Pieces N → Pieces N → Prop where
  | glue {k : ℕ} (i : V (k+1)) (t : Δ k) (a : N (k+1)) :
    Face d ⟨k+1,stdSimplex.map i.succAbove t,a⟩ ⟨k,t,d k i a⟩

abbrev BGamma (n : ℕ) := Quot (Face (germFace n))
abbrev BGL (n : ℕ) := Quot (Face (linearFace n))

/-- Keep the weights and apply the derivative to each arrow. -/
def normal (n : ℕ) : BGamma n → BGL n :=
  Quot.lift (fun z : Pieces (GermNerve n) => Quot.mk _ ⟨z.1,z.2.1,differentiate z.2.2⟩)
    (by
      rintro _ _ e
      cases e with | glue i t a => exact Quot.sound (.glue i t (differentiate a)))

def vertex (n : ℕ) : BGL n :=
  Quot.mk _ ⟨0,stdSimplex.vertex 0,fun _ _ => 1,fun _ => rfl,fun _ _ _ => (one_mul _).symm⟩

/-- The homotopy fiber, with the subspace and compact-open topologies. -/
abbrev Framed (n : ℕ) :=
  {z : BGamma n × C(I,BGL n) // z.2 0 = normal n z.1 ∧ z.2 1 = vertex n}

def origin (n : ℕ) : GermNerve n 0 := by
  refine ⟨(fun _ => 0,fun _ _ => identity 0),fun _ _ => ⟨rfl,rfl⟩,fun _ => rfl,?_⟩
  intro _ _ _
  exact ⟨trivial n,trivial n,0,Set.mem_univ _,Set.mem_univ _,rfl,rfl,
    Quot.sound (show same _ _ from ⟨rfl,Filter.EventuallyEq.rfl⟩)⟩

def basepoint (n : ℕ) : Framed n := by
  refine ⟨(Quot.mk _ ⟨0,stdSimplex.vertex 0,origin n⟩,
    ContinuousMap.const _ (vertex n)),?_,rfl⟩
  exact congrArg (fun a : LinearNerve n 0 => Quot.mk (Face (linearFace n))
    ⟨0,stdSimplex.vertex 0,a⟩) (Subtype.ext (funext fun _ => funext fun _ => fderiv_id.symm))

/-- Connectivity through degree n + 1 at every point of the path fiber. -/
def QuestionAt (n : ℕ) : Prop :=
  ∀ y : Framed n, ∀ i : ℕ, i ≤ n + 1 →
    Subsingleton (HomotopyGroup.Pi i (Framed n) y)

/-- The question in every positive codimension at the chosen order. -/
def Question : Prop := ∀ n : ℕ, 0 < n → QuestionAt n

/-- All positive finite differentiability orders, including order one. -/
def AllOrders : Prop := ∀ s : FiniteDirect.Regularity, @Question s

/-- In codimension one at order two, the fiber is path connected and
both the first and second homotopy groups vanish at each point. -/
def CriticalLine : Prop := @QuestionAt ⟨1⟩ 1

end PlainFiniteHaefliger
