import RowRateIteration
import AnyEvalRows
import TameBalanced
import RapidCriterion

/-! The interface between a single evaluated stage and the induction
over all stages of the same smooth plane relator. -/
noncomputable section
namespace HaefligerThurston.Dimension

variable {dim : ℕ}
abbrev coreDim (dim : ℕ) := HaefligerThurston.Factor.Concrete.core (Fin (dim+2))

open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Rapid HaefligerThurston.Tame HaefligerThurston.RowRate
open HaefligerThurston.Post MeasureTheory Metric
open HaefligerThurston

def Input (i : ℕ) (σ : ℝ) (L : ℕ) (g : (HaefligerThurston.DimGroup dim)) :=
  Inside g.val (stageRadius i).val ∧ gauge g L ≤ σ^24

def Principal (i : ℕ) (σ : ℝ) (g : (HaefligerThurston.DimGroup dim)) :=
  Inside g.val (stageRadius i).val ∧ gauge g (coreDim dim) ≤ σ^32

structure Program (μ : Measure (HaefligerThurston.DimSpace dim)) (m : ℕ) where
  B : Book
  finite : B.FiniteVars
  D : ℝ
  Dge : 1 ≤ D
  C : ℝ
  Cge : 1 ≤ C
  L : ℕ
  Lge : (coreDim dim) ≤ L
  P : ℕ
  floor : ℕ
  price : ℕ → ℝ
  cutoff : ℕ → ℝ
  rates : ∀ n, 1 ≤ price n ∧ 0 < cutoff n
  run : ∀ (σ : Row → ℝ), (∀ q, 0 < σ q) → (∀ q, σ q * D^(q.2+1) ≤ 1) →
    ∃ aux target : Row → Word (HaefligerThurston.DimGroup dim) → (HaefligerThurston.DimGroup dim) → Prop,
      ∀ (q : Row) (l : Word (HaefligerThurston.DimGroup dim)), l.length = Rows.length B m q.2 →
        RowIn (Input q.2 (σ q) L) l → val l = 1 →
        Rows.Granted B (aux q l) (target q l) l ∧
        (∀ g, target q l g → Principal (q.2+1) ((σ q)^2) g) ∧
        (∀ g, target q l g → aux q l g) ∧
        (∀ g, aux q l g → Inside g.val 2 ∧ gauge g (coreDim dim) ≤ C * (σ q)^2) ∧
        (∀ n ≥ floor, σ q ≤ cutoff n → ∀ g, aux q l g →
          sob μ n g ≤ price n^(q.2+1) * (σ q)⁻¹^P * height μ n l)

end HaefligerThurston.Dimension
