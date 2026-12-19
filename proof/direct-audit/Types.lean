import PlainQuestion
import DirectQuestion

/-!
The audit restates the goals with only the question modules loaded.
All definitions in this file are inlined into the independent kernel
checks. No declaration from this file is added to either replay branch.
-/
noncomputable section
namespace EndpointTypes
open scoped Topology ContDiff unitInterval
open Filter

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Matrix (n : ℕ) := E n →L[ℝ] E n
abbrev V (k : ℕ) := Fin (k+1)
abbrev Δ (k : ℕ) := ↥(stdSimplex ℝ (V k))
variable {n k : ℕ}

/- For the connectivity target, give the spatial germs, the derivative
and both nerve levels directly. Use the question's inductive family
for the zero-weight face relation. -/

abbrev Chart (n : ℕ) := {f : OpenPartialHomeomorph (E n) (E n) //
  ContDiffOn ℝ ∞ f f.source ∧ ContDiffOn ℝ ∞ f.symm f.target}

abbrev Sample (n : ℕ) := Σ f : Chart n, ↥f.val.source

def atSource (a b : Sample n) : Prop :=
  a.2.val = b.2.val ∧ a.1.val =ᶠ[𝓝 a.2.val] b.1.val

abbrev Germ (n : ℕ) := Quot (@atSource n)

def germ (f : Chart n) (x : E n) (h : x ∈ f.val.source) : Germ n :=
  Quot.mk _ ⟨f,x,h⟩

def src : Germ n → E n :=
  Quot.lift (fun a : Sample n => a.2.val) fun _ _ e => e.1

def tgt : Germ n → E n :=
  Quot.lift (fun a : Sample n => a.1.val a.2.val)
    fun _ b e => e.2.eq_of_nhds.trans (congrArg b.1.val e.1)

def linear : Germ n → Matrix n :=
  Quot.lift (fun a : Sample n => fderiv ℝ a.1.val a.2.val)
    fun _ b e => e.2.fderiv_eq.trans (congrArg (fderiv ℝ b.1.val) e.1)

def unit (x : E n) : Germ n :=
  germ ⟨OpenPartialHomeomorph.refl _,contDiffOn_id,contDiffOn_id⟩ x (Set.mem_univ _)

def composite (a b c : Germ n) : Prop :=
  ∃ (f g : Chart n) (x : E n) (h : x ∈ f.val.source) (j : f.val x ∈ g.val.source),
    a = germ f x h ∧ b = germ g (f.val x) j ∧
    c = germ ⟨f.val.trans g.val,g.property.1.comp_inter f.property.1,
      f.property.2.comp_inter g.property.2⟩ x ⟨h,j⟩

abbrev Strings (n k : ℕ) :=
  {p : (V k → E n) × (V k → V k → Germ n) //
    (∀ i j, src (p.2 i j) = p.1 i ∧ tgt (p.2 i j) = p.1 j) ∧
    (∀ i, p.2 i i = unit (p.1 i)) ∧
    ∀ i j l, composite (p.2 i j) (p.2 j l) (p.2 i l)}

abbrev Matrices (n k : ℕ) :=
  {A : V k → V k → Matrix n // (∀ i, A i i = 1) ∧
    ∀ i j l, A i l = A j l * A i j}

def dropGerm (n k : ℕ) (i : V (k+1)) (p : Strings n (k+1)) : Strings n k :=
  ⟨(p.val.1 ∘ i.succAbove,fun j l => p.val.2 (i.succAbove j) (i.succAbove l)),
    (PlainHaefliger.germFace n k i p).property⟩

def dropMatrix (n k : ℕ) (i : V (k+1)) (p : Matrices n (k+1)) : Matrices n k :=
  ⟨fun j l => p.val (i.succAbove j) (i.succAbove l),
    (PlainHaefliger.linearFace n k i p).property⟩

def tangent (p : Strings n k) : Matrices n k :=
  ⟨fun i j => linear (p.val.2 i j),(PlainHaefliger.differentiate p).property⟩

abbrev Source (n : ℕ) := Quot (PlainHaefliger.Face (dropGerm n))
abbrev Target (n : ℕ) := Quot (PlainHaefliger.Face (dropMatrix n))

def normal (n : ℕ) : Source n → Target n :=
  Quot.lift (fun z : Σ j, Δ j × Strings n j => Quot.mk _ ⟨z.1,z.2.1,tangent z.2.2⟩)
    (by
      rintro _ _ e
      cases e with
      | glue i t a => exact Quot.sound (.glue i t (tangent a)))

def tip (n : ℕ) : Target n :=
  Quot.mk _ ⟨0,stdSimplex.vertex 0,fun _ _ => 1,fun _ => rfl,fun _ _ _ => (one_mul _).symm⟩

def origin (n : ℕ) : Source n :=
  Quot.mk _ ⟨0,stdSimplex.vertex 0,
    (fun _ => 0,fun _ _ => unit 0),(PlainHaefliger.origin n).property⟩

abbrev Fiber (n : ℕ) :=
  {z : Source n × C(I,Target n) // z.2 0 = normal n z.1 ∧ z.2 1 = tip n}

def center (n : ℕ) : Fiber n :=
  ⟨(origin n,ContinuousMap.const _ (tip n)),(PlainHaefliger.basepoint n).property⟩

def connectivityTarget : Prop :=
  ∀ n i : ℕ, i ≤ 2*n →
    Subsingleton (HomotopyGroup (Fin i) (Fiber n) (center n))

example (n : ℕ) : PlainHaefliger.Framed n = Fiber n := rfl
example (n : ℕ) : PlainHaefliger.basepoint n = center n := rfl
example : PlainHaefliger.Question = connectivityTarget := rfl

/- The other branch has no PlainQuestion declarations. Here use the
project's two groupoid diagrams and reconstruct their quotient spaces,
normal realization, endpoint conditions, round sphere and closed ball. -/

namespace Round
open HaefligerThurston.Geometric

abbrev Group (n : ℕ) := (Matrix n)ˣ
abbrev BG (n : ℕ) := Quot (Diagram.Glue (gamma (E n)))
abbrev BL (n : ℕ) := Quot (Diagram.Glue (bar (Group n)))

def derivativeString (a : HaefligerThurston.Geometric.Strings (E n) k) : Lists (Group n) k :=
  ⟨fun i j => derivative (a.val.2 i j),(normalSimplex (E n) k a).property⟩

def derivativeMap (n : ℕ) : BG n → BL n :=
  Quot.lift (fun p : (gamma (E n)).Pieces =>
    Quot.mk _ ⟨p.1,p.2.1,derivativeString p.2.2⟩)
    (by
      rintro _ _ h
      cases h with
      | @face k i t a => exact Quot.sound (Diagram.Glue.face (D:=bar (Group n)) i t (derivativeString (n:=n) (k:=k+1) a)))

def vertex (n : ℕ) : BL n :=
  Quot.mk _ ⟨0,stdSimplex.vertex 0,fun _ _ => 1,fun _ => rfl,fun _ _ _ => (one_mul _).symm⟩

abbrev Space (n : ℕ) :=
  {z : BG n × C(I,BL n) // z.2 0 = derivativeMap n z.1 ∧ z.2 1 = vertex n}

abbrev Sphere (d : ℕ) := ↥(Metric.sphere (0 : E d) 1)
abbrev Ball (d : ℕ) := ↥(Metric.closedBall (0 : E d) 1)

def includeBoundary {d : ℕ} (z : Sphere d) : Ball d :=
  ⟨z.val,Metric.sphere_subset_closedBall z.property⟩

def fill (n d : ℕ) : Prop :=
  ∀ f : C(Sphere d,Space n), ∃ g : C(Ball d,Space n),
    ∀ z : Sphere d, g (includeBoundary z) = f z

example (n : ℕ) : Framed n = Space n := rfl
end Round

def extensionTarget : Prop :=
  ∀ n : ℕ, 0 < n → ∀ i : ℕ, i ≤ 2*n → Round.fill n (i+1)

example : DirectQuestion.Extension = extensionTarget := rfl

/- Well-typed negative controls. Each branch also checks rejection of
a leading False premise, added directly by the kernel walker. -/

def connectivityPositiveRank : Prop :=
  ∀ n : ℕ, 0 < n → ∀ i : ℕ, i ≤ 2*n →
    Subsingleton (HomotopyGroup (Fin i) (Fiber n) (center n))

def connectivityPositiveDegree : Prop :=
  ∀ n i : ℕ, 0 < i → i ≤ 2*n →
    Subsingleton (HomotopyGroup (Fin i) (Fiber n) (center n))

def connectivityOpenEndpoint : Prop :=
  ∀ n i : ℕ, i < 2*n →
    Subsingleton (HomotopyGroup (Fin i) (Fiber n) (center n))

def connectivityUnframed : Prop :=
  ∀ n i : ℕ, i ≤ 2*n →
    Subsingleton (HomotopyGroup (Fin i) (Source n) (origin n))

abbrev ConstantFiber (n : ℕ) :=
  {z : Source n × C(I,Target n) // z.2 0 = tip n ∧ z.2 1 = tip n}

def connectivityConstantNormal : Prop :=
  ∀ n i : ℕ, i ≤ 2*n →
    Subsingleton (HomotopyGroup (Fin i) (ConstantFiber n)
      ⟨(origin n,ContinuousMap.const _ (tip n)),rfl,rfl⟩)

def extensionAllRanks : Prop := ∀ n i : ℕ, i ≤ 2*n → Round.fill n (i+1)

def extensionPositiveDegree : Prop :=
  ∀ n : ℕ, 0 < n → ∀ i : ℕ, 0 < i → i ≤ 2*n → Round.fill n (i+1)

def extensionOpenEndpoint : Prop :=
  ∀ n : ℕ, 0 < n → ∀ i : ℕ, i < 2*n → Round.fill n (i+1)

def extensionWrongDimension : Prop :=
  ∀ n : ℕ, 0 < n → ∀ i : ℕ, i ≤ 2*n → Round.fill n i

def extensionIgnoreBoundary : Prop :=
  ∀ n : ℕ, 0 < n → ∀ i : ℕ, i ≤ 2*n →
    ∀ f : C(Round.Sphere (i+1),Round.Space n),
      ∃ _g : C(Round.Ball (i+1),Round.Space n), ∀ z, f z = f z

def extensionUnframed : Prop :=
  ∀ n : ℕ, 0 < n → ∀ i : ℕ, i ≤ 2*n →
    ∀ f : C(Round.Sphere (i+1),Round.BG n), ∃ g : C(Round.Ball (i+1),Round.BG n),
      ∀ z, g (Round.includeBoundary z) = f z

end EndpointTypes
