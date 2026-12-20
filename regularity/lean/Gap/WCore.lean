import Gap.WBase
import FiniteCritical.SpectralLocal
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Prod

/-! # Coordinatewise scalar averaging with continuous cutoffs -/
noncomputable section
namespace Gap.W
open MeasureTheory Critical.Spectral

abbrev X (n : ℕ) := Fin n → ℝ
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Hn (n : ℕ) := Lp ℝ 2 (volume : Measure (E n))
def θ (x : ℝ) : ℝ := max 0 (min 1 (2 * (3 - |x|)))
def raw (M : Mat ℝ) (x : ℝ) : ℝ := (M.a*x+M.b) / safeDen (M.den x)
def wt (M : Mat ℝ) (x : ℝ) : ℝ :=
  θ x * |safeDen (M.den x)|⁻¹ * θ (raw M x)

def xy {n : ℕ} (A : Fin n → Mat ℝ) (y : E n) : E n :=
  WithLp.toLp 2 (fun j => raw (A j) (y j))

variable {δ e : ℝ} (S : ScalarData δ e) {n : ℕ}

def cf (i : S.I) (x : ℝ) : ℝ := (Fintype.card S.I : ℝ)⁻¹ * wt (S.A i) x
def v (l : S.J) (t : ℝ) : ℝ := θ t * S.u l t

def line (f : ℝ → ℝ) (t : ℝ) : ℝ := ∑ i, cf S i t * f (raw (S.A i) t)
def trf (n : ℕ) (f : X n → ℝ) (x : X n) : ℝ :=
  ∑ i : Fin n → S.I, (∏ j, cf S (i j) (x j)) * f (fun j => raw (S.A (i j)) (x j))

def vv (l : Fin n → S.J) (x : X n) : ℝ := ∏ j, v S (l j) (x j)
def part (l : S.J) (f : X (n+1) → ℝ) (y : X n) : ℝ :=
  ∫ t : ℝ, v S l t * f (Fin.cons t y)
def rest (f : X (n+1) → ℝ) (t : ℝ) (y : X n) : ℝ :=
  trf S n (fun z => f (Fin.cons t z)) y

structure ScalarBounds : Prop where
  norm : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
    (∫ x, line S f x ^ 2) ≤ ∫ x, f x ^ 2
  gap : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
    (∫ x, line S f x ^ 2) ≤
      e^2 * (∫ x, f x ^ 2) + ∑ j, (∫ x, v S j x * f x)^2
  bessel : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f →
    (∑ j, (∫ x, v S j x * f x)^2) ≤ 2 * (∫ x, f x ^ 2)

structure ProductBounds (n : ℕ) : Prop where
  norm : ∀ f : X n → ℝ, Continuous f → HasCompactSupport f →
    (∫ x, trf S n f x ^ 2) ≤ ∫ x, f x ^ 2
  gap : ∀ f : X n → ℝ, Continuous f → HasCompactSupport f →
    (∫ x, trf S n f x ^ 2) ≤ ((2:ℝ)^n - 1)*e^2 * (∫ x, f x ^ 2)
       + ∑ l : Fin n → S.J, (∫ x, vv S l x * f x)^2

end Gap.W
