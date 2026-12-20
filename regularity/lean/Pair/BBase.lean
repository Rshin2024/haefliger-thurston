import Pair.AInterface

/-! # The two scalar permutation cocycles after fiber averaging -/
noncomputable section
namespace HTPair.B
variable {G : Type} [Group G]

def Detect (F : Fin 2 → G) (flatG : G → Prop) : Prop :=
  ∃ ω : (Fin 2 → G) → ℝ,
    (∀ b : Fin 3 → G, ∑ j : Fin 4, (-1:ℝ)^j.val * ω (M.face (p:=2) j b) = 0) ∧
    (∀ σ : Equiv.Perm (Fin 2), ω (F ∘ σ) = if σ = 1 then 1 else 0) ∧
    ∀ b, (∃ i, flatG (b i)) → ω b = 0

structure Test (F : Fin 2 → G) (flatG : G → Prop) where
  Q : Type
  act : G →* Equiv.Perm Q
  W : G → Fin 2 → Q → ℝ
  law : ∀ g h i x, W (g*h) i x = W h i x + W g i (act h x)
  sq : ∀ g i, Summable (fun x => (W g i x)^2)
  zero : ∀ g, flatG g → ∀ i x, W g i x = 0
  miss : ∀ i j, i ≠ j → ∀ x, W (F i) j x = 0
  equal : ∀ x, W (F 0) 0 x = W (F 1) 1 x
  pos : ∃ x, 0 < W (F 0) 0 x

end HTPair.B

