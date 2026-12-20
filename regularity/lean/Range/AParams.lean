import Range.AAddress
import Range.APhaseDef

/-! # Numerical assumptions and digit specifications -/
noncomputable section
namespace HTRange.A
open FiniteTransport

def weightBase (p : ℕ) : ℝ := 16 * (p + 1 : ℝ)
def detect (p L : ℕ) : ℝ := 1 / (weightBase p ^ p * L)

structure Params (p n d B L J : ℕ) where
  q : ℝ
  σ : ℝ
  C : ℝ
  H : ℝ
  hp : 0 < p
  hd : 0 < d
  hn : p*d < n
  hB : 4 ≤ B
  hL : 2 ≤ L
  hJ : 2 ≤ J
  size : B = L^d*J
  radix : L = J^p
  pos : 0 < q
  small : q ≤ 1/4
  rate : (B : ℝ) * q^d = 2
  bound : 100 * ((n:ℝ)+p+1) ≤ C
  high : 10*C*16^((3^p)^2 : ℕ) ≤ H
  wide : 8*H*q < σ/2
  marker : 16*C*q ≤ σ
  short : σ ≤ 1/8
  clear : 4*σ ≤ detect p L

variable {p n d B L J : ℕ}

structure Digits (s : Params p n d B L J) where
  F : ℕ → Addr p → E n
  shared : Fin n
  D : ℝ
  Dpos : 0 ≤ D
  bound : ∀ j a, Legal B a → j ≤ a.1 → ‖F j a‖ ≤ s.C
  depth : ∀ j a, Legal B a → j ≤ a.1 → F (j+1) (up B a) = F j a
  depth_zero : ∀ a, Legal B a → F 0 (up B a) = F 0 a
  step : ∀ j a i, Legal B a → Legal B (inc a i) → j ≤ a.1 →
    dist (F j (inc a i)) (F j a) ≤ D / (B:ℝ)^j
  same : ∀ j a b, Legal B a → Legal B b → j ≤ a.1 → j ≤ b.1 →
    Res B j a b → status B j a = status B j b → F j a = F j b
  common : ∀ j a b, Legal B a → Legal B b → j ≤ a.1 → j ≤ b.1 →
    Res B j a b → F j a shared = F j b shared
  sep : ∀ j a b, Legal B a → Legal B b → j < a.1 → j < b.1 →
    Res B j a b → ¬Res B (j+1) a b → detect p L ≤ dist (F (j+1) a) (F (j+1) b)
  collar : ∀ j a b, Legal B a → Legal B b → j < a.1 → j < b.1 →
    Res B j a b → status B j a ≠ status B j b → ∃ i : Fin n, i ≠ shared ∧
      (4 ≤ |F j a i - F j b i| ∨
      (0 ≤ F j a i - F j b i ∧ 3 ≤ F (j+1) a i - F (j+1) b i) ∨
      (F j a i - F j b i ≤ 0 ∧ F (j+1) a i - F (j+1) b i ≤ -3))
  bottom : ∀ a b, Legal B a → Legal B b → a.1 = 0 → b.1 = 0 →
    a ≠ b → 4 ≤ dist (F 0 a) (F 0 b)

end HTRange.A
