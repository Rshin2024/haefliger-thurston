import Peak.PForm
import Peak.WGridInterface

/-! # Masks of a finite family of test sequences -/
noncomputable section
namespace Peak
open Filter

structure Masks {d : Shape} {ι : Type} [Fintype ι] (A : ι → Maps d)
    (N : ℕ → ℕ) (G : ∀ m, Grid d (N m)) (μ : ℝ) where
  L : Type
  fin : Fintype L
  w : L → ℕ → Weight d
  rep : L → ι → ι
  t : L → ι → ℝ
  J : ℕ
  C : ℝ
  one : 1 ≤ C
  form : ∀ l m, Form (G m) C J (w l m)
  slow : ∀ l, Slow N (w l)
  nonneg : ∀ l m k y, 0 ≤ w l m k y
  sum : ∀ m k y, (∑ l ∈ @Finset.univ L fin, w l m k y) ≤ 1
  floor : ∀ l m k y, w l m k y ≠ 0 → 1/2 ≤ (G m).total y
  pos : ∀ l a, 0 < t l a
  le : ∀ l a, t l a ≤ 1
  small : ∀ l a m k y, w l m k y ≠ 0 → t l a ^ d.p ≤ jac (A a m) y
  large : ∀ l a m k y, w l m k y ≠ 0 → t l a < 1 → jac (A a m) y ≤ 4 * t l a ^ d.p
  idem : ∀ l a, rep l (rep l a) = rep l a
  near : ∀ l a b m k y, w l m k y ≠ 0 → rep l a = rep l b →
    band (N m) k * dist (A a m y) (A b m y) ≤ 2 * ((N m : ℝ) + 1)
  far : ∀ l a b m k y, w l m k y ≠ 0 → rep l a ≠ rep l b →
    4 * ((N m : ℝ) + 1) ≤ band (N m) k * dist (A a m y) (A b m y)
  agree : ∀ᶠ m in atTop, ∀ l l' k y y',
    band (N m) k * dist y y' ≤ 1 → w l m k y ≠ 0 → w l' m k y' ≠ 0 → rep l = rep l'
  mass : ∀ᶠ m in atTop, μ ≤ ∑ l ∈ @Finset.univ L fin, (G m).mass (w l m)

attribute [instance] Masks.fin

end Peak
