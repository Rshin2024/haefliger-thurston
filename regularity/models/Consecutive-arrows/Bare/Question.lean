import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Analysis.Normed.Ring.Units

/-! # A standalone question in the usual consecutive-arrow nerves

There are no project imports. A germ simplex has k arrows. A linear
simplex has k invertible real endomorphisms. Faces are specified by
deletion or ordinary composition, including at the two ends. -/

noncomputable section
namespace StandardGerms
open scoped Topology ContDiff unitInterval

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev LinearGroup (n : ℕ) := (E n →L[ℝ] E n)ˣ
abbrev V (k : ℕ) := Fin (k+1)
abbrev Simplex (k : ℕ) := ↥(stdSimplex ℝ (V k))

-- Use the open-sheet topology, obtained as a quotient of the disjoint union.
abbrev Chart (r : ℕ∞) (n : ℕ) := {f : OpenPartialHomeomorph (E n) (E n) //
    ContDiffOn ℝ (r : ℕ∞ω) f f.source ∧ ContDiffOn ℝ (r : ℕ∞ω) f.symm f.target}
abbrev Pointed (r : ℕ∞) (n : ℕ) := Σ f : Chart r n, ↥f.val.source
variable {n k : ℕ} {r : ℕ∞}
def agree (a b : Pointed r n) := a.2.val = b.2.val ∧ a.1.val =ᶠ[𝓝 a.2.val] b.1.val
abbrev Germ (r : ℕ∞) (n : ℕ) := Quot (@agree n r)
def src : Germ r n → E n := Quot.lift (fun u => u.2.val) (fun _ _ h => h.1)
def dst : Germ r n → E n := Quot.lift (fun u => u.1.val u.2.val)
  (fun _ v h => h.2.eq_of_nhds.trans (congrArg v.1.val h.1))
def diff : Germ r n → E n →L[ℝ] E n := Quot.lift (fun u => fderiv ℝ u.1.val u.2.val)
  (fun _ v h => h.2.fderiv_eq.trans (congrArg (fderiv ℝ v.1.val) h.1))

def join (a b c : Germ r n) : Prop :=
  ∃ (f g : Chart r n) (x : E n) (h : x ∈ f.val.source) (j : f.val x ∈ g.val.source),
    a = Quot.mk _ ⟨f,x,h⟩ ∧ b = Quot.mk _ ⟨g,f.val x,j⟩ ∧
    c = Quot.mk _ ⟨⟨f.val.trans g.val,g.property.1.comp_inter f.property.1,
        f.property.2.comp_inter g.property.2⟩,x,h,j⟩

abbrev Chain (r : ℕ∞) (n k : ℕ) :=
  {p : (V k → E n) × (Fin k → Germ r n) //
    ∀ i, src (p.2 i) = p.1 i.castSucc ∧ dst (p.2 i) = p.1 i.succ}

def germFace (j : V (k+1)) (u : Chain r n (k+1)) (v : Chain r n k) : Prop :=
  (∀ i, v.val.1 i = u.val.1 (j.succAbove i)) ∧
  ∀ i : Fin k, if i.val+1 < j.val then v.val.2 i = u.val.2 i.castSucc
    else if j.val ≤ i.val then v.val.2 i = u.val.2 i.succ
    else join (u.val.2 i.castSucc) (u.val.2 i.succ) (v.val.2 i)

def linearFace (j : V (k+1)) (u : Fin (k+1) → LinearGroup n) (v : Fin k → LinearGroup n) : Prop :=
  ∀ i : Fin k, v i = if i.val+1 < j.val then u i.castSucc
    else if j.val ≤ i.val then u i.succ else u i.succ * u i.castSucc

abbrev Parts (X : ℕ → Type) := Σ k, Simplex k × X k
inductive Glue {X : ℕ → Type} (face : ∀ k, V (k+1) → X (k+1) → X k → Prop) :
    Parts X → Parts X → Prop where
  | step {k : ℕ} (j : V (k+1)) (t : Simplex k) (u : X (k+1)) (v : X k) (h : face k j u v) :
      Glue face ⟨k+1,stdSimplex.map j.succAbove t,u⟩ ⟨k,t,v⟩
abbrev BGerms (r : ℕ∞) (n : ℕ) := Quot (@Glue (Chain r n) (fun _ => germFace))
abbrev BGL (n : ℕ) := Quot (@Glue (fun k => Fin k → LinearGroup n) (fun _ => linearFace))
def vertex (n : ℕ) : BGL n := Quot.mk _ ⟨0,stdSimplex.vertex 0,1⟩

/-- Require the map to apply the derivative to every arrow with the same weights. -/
def Derivative (D : C(BGerms r n,BGL n)) : Prop :=
  ∀ (k : ℕ) (t : Simplex k) (u : Chain r n k), ∃ v : Fin k → LinearGroup n,
    (∀ i, (v i).val = diff (u.val.2 i)) ∧ D (Quot.mk _ ⟨k,t,u⟩) = Quot.mk _ ⟨k,t,v⟩

abbrev Fiber (D : C(BGerms r n,BGL n)) :=
  {z : BGerms r n × C(I,BGL n) // z.2 0 = D z.1 ∧ z.2 1 = vertex n}

def Bound (D : C(BGerms r n,BGL n)) : Prop :=
  ∀ x : Fiber D, ∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (Fiber D) x)

def Conjecture : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ r : ℕ∞, 1 ≤ r → ∀ D : C(BGerms r n,BGL n), Derivative D → Bound D

end StandardGerms
