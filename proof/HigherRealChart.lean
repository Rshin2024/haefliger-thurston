import HigherRealGraph

/-! Construction of the semidirect chart from the actual polynomial
evaluation, the support retraction and a graded cutoff. -/

noncomputable section
namespace HaefligerThurston.WeightedCE
open Module Grading Pinned Pinned.External

variable {M R A : Type} [LieRing M] [LieAlgebra ℚ M] {G : Grading M}
    {I O J : Submodule ℚ M} [Fintype R] [DecidableEq R]
    [AddCommGroup A] [Module ℚ A]

namespace ScalarData
variable (D : ScalarData G I R A) (K : Cut G I O J) (b : ℤ)

def vector : (R → A) →ₗ[ℚ] (D.graph b).total :=
  (D.graph b).supported.comp (D.put.codRestrict I D.land)

lemma vector_snd (v : R → A) : (D.graph b).snd (D.vector b v) = D.put v := rfl

lemma vector_mem (v : R → A) : D.vector b v ∈ (D.graph b).B := rfl

lemma vector_reconstruct {v : (D.graph b).total} (hv : v ∈ (D.graph b).B) :
    D.vector b (D.get ((D.graph b).snd v)) = v :=
  Subtype.ext (Prod.ext (show 0 = (D.graph b).fst v from (show (D.graph b).fst v=0 from hv).symm)
    (D.right _ ((D.graph b).in_support hv)))

def fieldMap : FieldBridge (D.graph b).letters (D.graph b).B (D.W b) where
  put := D.vector b
  get := D.get.comp (D.graph b).snd
  land := D.vector_mem b
  left := D.left
  right _ := D.vector_reconstruct b
  action f v := Subtype.ext (Prod.ext (lie_zero f) (D.mixed b f v))

def preliminary : Preliminary I O J (D.graph b).B where
  cutoff := K.χ.comp (D.graph b).snd
  land _ := K.land _
  error x y := K.error ((D.graph b).snd x) ((D.graph b).snd y)
  mixed x hx y := K.mixed _ ((D.graph b).in_support hx) ((D.graph b).snd y)
  inner x hx := by
    have h := (D.graph b).in_support hx
    rw [LinearMap.comp_apply,K.fix _ h]
    exact h
  ordinary := (D.vector b).comp D.get
  lie := by
    intro x hx y hy
    rw [err,sub_eq_zero]
    apply Subtype.ext
    refine Prod.ext (lie_zero (0:Positive R ℚ)) ?_
    change ⁅D.put (D.get x),D.put (D.get y)⁆ = D.put (D.get ⁅x,y⁆)
    rw [D.right _ hx,D.right _ hy,D.right _ ((D.graph b).closed _ _ hy)]
  image x _ := D.vector_mem b _
  agree x hx := by
    change K.χ (D.put (D.get x)) = x
    rw [D.right x hx,K.fix x hx]

def letters : ChartLetters (P:=fun b => (D.graph b).P) G (D.preliminary K) R where
  polynomial b := (D.graph b).letters
  positive b hb x := K.graded.lower (D.positive b hb x)
  ordinary b hb a x hx := by
    refine ⟨D.vector_mem b _,?_⟩
    change K.χ (D.put (D.get x)) ∈ G.lower a
    exact K.graded.lower (D.decode b hb a _ (D.encode b hb a x hx))

def calculus : Calculus (D.letters K) A where
  system := D.W
  filt := D.filt
  cost := D.control
  fields := D.fieldMap
  components := by
    intro b hb r x hx a
    have h : K.χ ((D.graph b).snd x) ∈ G.lower r := hx.2
    rw [K.fix _ ((D.graph b).in_support hx.1)] at h
    exact D.encode b hb r _ h a
  synthesis := by
    intro b hb r a x hx
    refine ⟨D.vector_mem b _,?_⟩
    change K.χ (D.put (Pi.single a x)) ∈ G.lower r
    apply K.graded.lower
    apply D.decode b hb
    intro j
    by_cases h : j=a
    · subst j;rw [Pi.single_eq_same];exact hx
    · rw [Pi.single_eq_of_ne h];exact Submodule.zero_mem _

def chart : ScalarChart G I O J R where
  L b := (D.graph b).total
  P b := (D.graph b).P
  B b := (D.graph b).B
  S b := (D.graph b).semidirect
  cutoff := D.preliminary K
  letters := D.letters K
  A := A
  calculus := D.calculus K

end ScalarData
end HaefligerThurston.WeightedCE
