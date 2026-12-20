import FiniteCritical.ComponentPaths
import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.Analysis.Convex.StdSimplex

/-!
# The compact-support model for the source of the disk comparison

The family on each closed simplex has uniform compact support and
continuous spatial jets through r. Normalization at vertex zero is
exactly quotient by constant right multiplication. Pullback includes
the corresponding change of base vertex.
-/

noncomputable section
namespace Critical.Component

open CategoryTheory Simplicial Equiv
open scoped unitInterval

abbrev Point (n : ℕ) := stdSimplex ℝ (Fin (n+1))
abbrev origin (n : ℕ) : Point n := stdSimplex.vertex 0

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (r n : ℕ)

structure Plot where
  val : Point n → Perm E
  regular : Family r val
  start : val (origin n) = 1

variable {E r n} {m k : ℕ} [FiniteDimensional ℝ E]

namespace Plot

omit [FiniteDimensional ℝ E] in
@[ext] theorem ext {p q : Plot E r n} (h : ∀ x, p.val x = q.val x) : p = q := by
  cases p
  cases q
  dsimp only at h
  cases funext h
  rfl

def normalize (p : Point n → Perm E) (h : Family r p) : Plot E r n where
  val x := p x * (p (origin n))⁻¹
  regular := h.mul (h.inv.precomp (continuous_const (y:=origin n)))
  start := mul_inv_cancel _

theorem normalize_eq {p q : Point n → Perm E} (hp : Family r p) (hq : Family r q) :
    normalize p hp = normalize q hq ↔ ∃ g : Perm E, ∀ x, p x = q x * g := by
  constructor
  · intro e
    refine ⟨(q (origin n))⁻¹ * p (origin n),?_⟩
    intro x
    have h : p x * (p (origin n))⁻¹ = q x * (q (origin n))⁻¹ :=
      congrArg (fun u : Plot E r n => u.val x) e
    rw [← mul_assoc,← h,inv_mul_cancel_right]
  · rintro ⟨g,h⟩
    apply ext
    intro x
    simp [normalize,h,mul_assoc]

def pull (p : Plot E r n) (f : Fin (m+1) → Fin (n+1)) : Plot E r m :=
  normalize (p.val ∘ stdSimplex.map f) (p.regular.precomp (stdSimplex.continuous_map _))

theorem pull_id (p : Plot E r n) : p.pull id = p := by
  apply ext
  intro x
  simp only [pull,normalize,Function.comp_apply,stdSimplex.map_id_apply,p.start,inv_one,mul_one]

theorem pull_comp (p : Plot E r n) (f : Fin (m+1) → Fin (n+1))
    (g : Fin (k+1) → Fin (m+1)) :
    p.pull (f ∘ g) = (p.pull f).pull g := by
  apply ext
  intro x
  simp [pull,normalize,stdSimplex.map_comp_apply,mul_assoc]

def face (p : Plot E r (n+1)) (i : Fin (n+2)) : Plot E r n := p.pull i.succAbove

end Plot

def source (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (r : ℕ) : SSet.{0} where
  obj s := Plot E r s.unop.len
  map f := ↾fun p => p.pull f.unop.toOrderHom
  map_id _ := ConcreteCategory.hom_ext _ _ (fun p => p.pull_id)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    exact p.pull_comp f.unop.toOrderHom g.unop.toOrderHom

theorem source_face (p : Plot E r (n+1)) (i : Fin (n+2)) :
    (source E r).δ i p = p.face i := rfl

abbrev clock : Point 1 ≃ₜ I := stdSimplexHomeomorphUnitInterval

def edge (p : Paths E r) : Plot E r 1 where
  val := p.val ∘ clock
  regular := (family p).precomp clock.continuous
  start := start p

theorem edge_surjective (p : Plot E r 1) : ∃ q : Paths E r, edge q = p := by
  have h : clock.symm 0 = origin 1 := clock.symm_apply_eq.mpr rfl
  let q : Paths E r := ⟨p.val ∘ clock.symm, by rw [Function.comp_apply,h,p.start],
    p.regular.precomp clock.symm.continuous⟩
  refine ⟨q,Plot.ext ?_⟩
  intro x
  exact congrArg p.val (clock.symm_apply_apply x)

end Critical.Component
