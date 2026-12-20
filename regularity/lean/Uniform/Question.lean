import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Homotopy.HomotopyGroup


/-!
# A single derivative path fiber for all standard positive differentiability orders

An order is an extended natural number with a positivity proof. The top
element means smooth differentiability. The definition of a chart uses
this order in both directions. All topology is inherited from Mathlib.
The nerve records the composites between all vertices, and the fat
realization identifies a zero weight with deletion of its vertex.
-/

noncomputable section
namespace RegularityProfile
open scoped Topology ContDiff unitInterval

class Regularity where
  val : ℕ∞
  pos : 1 ≤ val

abbrev degree [s : Regularity] : ℕ∞ω := ↑s.val

@[simp] theorem one_le_degree [s : Regularity] : 1 ≤ degree := by
  exact WithTop.coe_le_coe.mpr s.pos

@[simp] theorem val_ne_zero [s : Regularity] : s.val ≠ 0 :=
  ne_of_gt (lt_of_lt_of_le zero_lt_one s.pos)

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Matrix (n : ℕ) := E n →L[ℝ] E n
abbrev V (k : ℕ) := Fin (k+1)
abbrev Δ (k : ℕ) := ↥(stdSimplex ℝ (V k))

variable [Regularity] {n k : ℕ}

/- Disjoint union of the chart domains, then quotient by equality of germs. -/
abbrev Chart (n : ℕ) := {f : OpenPartialHomeomorph (E n) (E n) //
  ContDiffOn ℝ degree f f.source ∧ ContDiffOn ℝ degree f.symm f.target}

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


/-- The order is an extended natural number at least 1.
No change to the space definition is made at the smooth endpoint. -/
abbrev Fiber (r : ℕ∞) (hr : 1 ≤ r) (n : ℕ) := @Framed ⟨r,hr⟩ n

def ConnectedInRange (r : ℕ∞) (hr : 1 ≤ r) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ x : Fiber r hr n, ∀ i : ℕ, i ≤ 2*n →
    Subsingleton (HomotopyGroup.Pi i (Fiber r hr n) x)

def SphereProperty (r : ℕ∞) (hr : 1 ≤ r) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ i : ℕ, i ≤ 2*n →
    ∀ f : C(↥(Metric.sphere (0 : E (i+1)) 1),Fiber r hr n),
      ∃ g : C(↥(Metric.closedBall (0 : E (i+1)) 1),Fiber r hr n),
        ∀ z : ↥(Metric.sphere (0 : E (i+1)) 1),
          g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩ = f z

abbrev smooth : Regularity := ⟨⊤,le_top⟩

abbrev finite (d : ℕ) : Regularity :=
  ⟨↑(d+1), by exact_mod_cast Nat.succ_pos d⟩

abbrev Sphere (k : ℕ) := ↥(Metric.sphere (0 : E (k+1)) 1)
abbrev Disk (k : ℕ) := ↥(Metric.closedBall (0 : E (k+1)) 1)

variable {X : Type} [TopologicalSpace X]

def Bounds (f : C(Sphere k,X)) : Prop :=
  ∃ g : C(Disk k,X), ∀ z : Sphere k, g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩ = f z

end RegularityProfile
