import AnyPrice

/-! The cost of the error list and of the returned factors at
one fixed high order. -/
noncomputable section
namespace HaefligerThurston.Dimension

variable {dim : ℕ}

open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Rapid HaefligerThurston.Tame HaefligerThurston.RowRate
open HaefligerThurston.Post MeasureTheory Metric
open HaefligerThurston
open scoped ContDiff


variable {μ : Measure (HaefligerThurston.DimSpace dim)} {J : ℕ} (P : Collar.Sobolev.Result μ J)
    (K : ℕ) (b : Budget) (F : ℕ → ℝ)

def envelope (μ : Measure (HaefligerThurston.DimSpace dim)) (i : ℕ) (l : Word (HaefligerThurston.DimGroup dim)) (n : ℕ) := F n ^ (i+1) * height μ n l

def wordBound (μ : Measure (HaefligerThurston.DimSpace dim)) (k : ℕ) (x : ℝ) (L : ℕ → ℝ) :=
  ∀ (A : (HaefligerThurston.DimGroup dim) → Prop), (∀ g, A g → inBall g ∧ gauge g (coreDim dim) ≤ x^2) →
    ∀ g, Bounded A k g → ∀ n ≥ (coreDim dim), ∀ B : ℝ, 0 ≤ B →
    (∀ y, A y → sob μ n y ≤ B) → sob μ n g ≤ L n * B

structure Rates (μ : Measure (HaefligerThurston.DimSpace dim)) (K : ℕ) (b : Budget) (F : ℕ → ℝ) where
  previous : ℕ → ℝ
  merged : ℕ → ℝ
  prevGe : ∀ n, 1 ≤ previous n
  mergeGe : ∀ n, 1 ≤ merged n
  fGe : ∀ n, 1 ≤ F n
  valid : AtScale (fun _ x => wordBound μ (errWidth K b) x previous ∧
    wordBound μ (K+1+K) x merged)

lemma rates [μ.IsAddHaarMeasure] (h : ∀ n, 1 ≤ F n) :
    Nonempty (Rates μ K b F) := by
  obtain ⟨A,hA,e⟩ := word_high μ (errWidth K b)
  obtain ⟨B,hB,f⟩ := word_high μ (K+1+K)
  exact ⟨⟨A,B,hA,hB,h,e.and f⟩⟩

variable {K b F} (R : Rates μ K b F)
namespace Rates
variable (n : ℕ)

def first (b : Budget) (F : ℕ → ℝ) : ℝ := b.C n * (2*F n)
def error : ℝ := R.previous n * first (b:=b) (F:=F) n
def factor : ℝ := feeWidth P (n-P.s) * (2 * R.error n)
def combine : ℝ := max (first (b:=b) (F:=F) n) (R.factor P n)
def last : ℝ := R.merged n * R.combine P n

include R in
lemma first_ge : 1 ≤ first (b:=b) (F:=F) n :=
  one_le_mul_of_one_le_of_one_le (b.Cone _) (one_le_mul_of_one_le_of_one_le (by norm_num) (R.fGe _))

lemma error_ge : 1 ≤ R.error n :=
  one_le_mul_of_one_le_of_one_le (R.prevGe _) (R.first_ge n)
lemma factor_ge : 1 ≤ R.factor P n :=
  one_le_mul_of_one_le_of_one_le (feeWidth_ge _ _) (one_le_mul_of_one_le_of_one_le
    (by norm_num) (R.error_ge n))
lemma combine_ge : 1 ≤ R.combine P n :=
  (R.factor_ge P n).trans (le_max_right ..)
lemma last_ge : 1 ≤ R.last P n :=
  one_le_mul_of_one_le_of_one_le (R.mergeGe _) (R.combine_ge P n)

variable {P n} {l : Word (HaefligerThurston.DimGroup dim)} {i : ℕ} {x : ℝ} {g : (HaefligerThurston.DimGroup dim)}

include R in
lemma base_bound (v : Price i x (height μ n l)) (hn : depth P ≤ n)
    (h : Base P b i x (envelope F μ i l) g) :
    sob μ n g ≤ bill i x b.P (height μ n l) (first (b:=b) (F:=F) n) :=
  (h.2.2 n hn).trans (v.base (R.fGe _) (b.Cone _) b.P)

lemma error_bound (v : Price i x (height μ n l)) (hn : depth P ≤ n)
    (old : wordBound μ (errWidth K b) x R.previous)
    (h : Short P K b i x (envelope F μ i l) g) :
    sob μ n g ≤ bill i x b.P (height μ n l) (R.error n) := by
  have k := (depth_core P).trans hn
  apply le_trans _ (v.scale (R.first_ge _) (R.prevGe _) le_rfl)
  exact old _ (fun _ hu => ⟨Base.inside hu,Base.core_le hu⟩) _ h.2.2 n k _
    (zero_le_one.trans (v.ge (R.first_ge _) _)) (fun _ q => R.base_bound v hn q)

end Rates
end HaefligerThurston.Dimension
