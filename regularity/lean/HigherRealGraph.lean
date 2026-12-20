import HigherRealWeighted
import Mathlib.Algebra.Lie.Prod

/-! The semidirect product as a graph thickened by a supported ideal.
Only the error of the cutoff on the ambient fields is needed. -/

noncomputable section
namespace HaefligerThurston.WeightedCE
open Module Grading Pinned Pinned.External

variable {M N : Type} [LieRing M] [LieAlgebra ℚ M] [LieRing N] [LieAlgebra ℚ N]

structure Graph (N : Type) [LieRing N] [LieAlgebra ℚ N] (I : Submodule ℚ M) where
  eval : N →ₗ[ℚ] M
  lie : ∀ x y, eval ⁅x,y⁆ = ⁅eval x,eval y⁆
  closed : Stable I

namespace Graph
variable {I : Submodule ℚ M} (D : Graph N I)

def total : LieSubalgebra ℚ (N × M) where
  carrier := {x | x.2 - D.eval x.1 ∈ I}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy
    change (x+y).2 - D.eval (x+y).1 ∈ I
    simp only [Prod.snd_add,Prod.fst_add,map_add,add_sub_add_comm]
    exact I.add_mem hx hy
  smul_mem' := by
    intro r x hx
    change (r • x).2 - D.eval (r • x).1 ∈ I
    simp only [Prod.smul_snd,Prod.smul_fst,map_smul,←smul_sub]
    exact I.smul_mem _ hx
  lie_mem' := by
    intro x y hx hy
    change ⁅x.2,y.2⁆ - D.eval ⁅x.1,y.1⁆ ∈ I
    rw [D.lie]
    have h1 := D.closed.left (show x.2-D.eval x.1 ∈ I from hx) y.2
    have h2 := D.closed (D.eval x.1) _ (show y.2-D.eval y.1 ∈ I from hy)
    rw [sub_lie] at h1
    rw [lie_sub] at h2
    have hz := I.add_mem h1 h2
    rw [sub_add_sub_cancel] at hz
    exact hz

def letter : N →ₗ[ℚ] D.total where
  toFun x := ⟨(x,D.eval x),by change D.eval x-D.eval x ∈ I;simp⟩
  map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (map_add _ _ _))
  map_smul' := fun _ _ => Subtype.ext (Prod.ext rfl (map_smul _ _ _))

def fst : D.total →ₗ[ℚ] N := (LinearMap.fst ℚ N M).comp D.total.subtype
def snd : D.total →ₗ[ℚ] M := (LinearMap.snd ℚ N M).comp D.total.subtype
def supported : I →ₗ[ℚ] D.total where
  toFun v := ⟨(0,v.val),by change v.val-D.eval 0 ∈ I;simp⟩
  map_add' := fun _ _ => Subtype.ext (Prod.ext (zero_add _).symm rfl)
  map_smul' := fun r _ => Subtype.ext (Prod.ext (smul_zero r).symm rfl)

def P := LinearMap.range D.letter
def B := LinearMap.ker D.fst

lemma in_support {v : D.total} (hv : v ∈ D.B) : D.snd v ∈ I := by
  have h : D.snd v-D.eval (D.fst v) ∈ I := v.property
  rw [show D.fst v = 0 from hv,map_zero,sub_zero] at h
  exact h

lemma letter_lie (x y : N) : D.letter ⁅x,y⁆ = ⁅D.letter x,D.letter y⁆ :=
  Subtype.ext (Prod.ext rfl (D.lie _ _))

def letters : Letters D.P N where
  put := D.letter
  get := D.fst
  land x := ⟨x,rfl⟩
  left _ := rfl
  right _ h := by obtain ⟨x,rfl⟩ := h;rfl
  lie := D.letter_lie

def semidirect : Semidirect D.P D.B where
  proj := LinearMap.id - D.letter.comp D.fst
  land v := by
    change D.fst (v-D.letter (D.fst v)) = 0
    rw [map_sub]
    exact sub_self (D.fst v)
  rest v := by
    refine ⟨D.fst v,?_⟩
    change D.letter (D.fst v) = v-(v-D.letter (D.fst v))
    rw [sub_sub_cancel]
  onB v hv := by
    change v-D.letter (D.fst v) = v
    rw [show D.fst v = 0 from hv,map_zero,sub_zero]
  onP _ hv := by
    obtain ⟨x,rfl⟩ := hv
    exact sub_self (D.letter x)
  closed := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact ⟨_,D.letter_lie x y⟩
  ideal x y hy := by
    change ⁅D.fst x,D.fst y⁆ = 0
    rw [show D.fst y = 0 from hy,lie_zero]

end Graph

structure Cut (G : Grading M) (I O J : Submodule ℚ M) where
  χ : M →ₗ[ℚ] M
  graded : G.Graded χ
  land : ∀ x, χ x ∈ J
  fix : ∀ x ∈ I, χ x = x
  error : ∀ x y, err χ x y ∈ O
  mixed : ∀ x ∈ I, ∀ y, err χ x y = 0

structure ScalarData (G : Grading M) (I : Submodule ℚ M) (R A : Type)
    [Fintype R] [DecidableEq R] [AddCommGroup A] [Module ℚ A] where
  graph : ℤ → Graph (Positive R ℚ) I
  positive : ∀ b, 1 ≤ b → ∀ x, (graph b).eval x ∈ G.lower b
  W : ℤ → Single R A
  put : (R → A) →ₗ[ℚ] M
  get : M →ₗ[ℚ] R → A
  land : ∀ x, put x ∈ I
  left : ∀ x, get (put x) = x
  right : ∀ x ∈ I, put (get x) = x
  mixed : ∀ b f x, ⁅(graph b).eval f,put x⁆ = put (fieldAction (W b) f x)
  filt : Filtration A
  control : filt.Control W
  encode : ∀ b, 1 ≤ b → ∀ r, ∀ x ∈ G.lower r, ∀ a, get x a ∈ filt.level b r
  decode : ∀ b, 1 ≤ b → ∀ r, ∀ x, (∀ a, x a ∈ filt.level b r) → put x ∈ G.lower r

end HaefligerThurston.WeightedCE
