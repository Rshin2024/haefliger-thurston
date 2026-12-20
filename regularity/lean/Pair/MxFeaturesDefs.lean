import Pair.PForm
import Mathlib.Topology.ContinuousMap.Algebra

/-! # Finite bounded Lipschitz observations on a space of marks -/
noncomputable section
namespace HTPair.Mx

variable {d : Shape} {Y G : Type} {J K : ℕ}

/-- Keep the frequency and select both indices in every pair of orbit features. -/
def featureSubset (j : Fin K → Fin J) (z : Features d J) : Features d K :=
  (z.1, fun i => z.2.1 (j i),
   fun ij => z.2.2.1 (j ij.1, j ij.2),
   fun ij => z.2.2.2.1 (j ij.1, j ij.2),
   fun ij => z.2.2.2.2 (j ij.1, j ij.2))

/-- Restricting a tuple commutes with taking features. -/
def FeatureCompat (features : ∀ J : ℕ, (Fin J → G) → Y → Features d J) : Prop :=
  ∀ J K (f : Fin J → G) (j : Fin K → Fin J) y,
    featureSubset j (features J f y) = features K (f ∘ j) y

variable [TopologicalSpace Y]

/-- An observation depending on finitely many entries by a globally bounded
Lipschitz function, with one common bound for its size and Lipschitz constant. -/
def Realizable (features : ∀ J : ℕ, (Fin J → G) → Y → Features d J)
    (W : C(Y, ℝ)) : Prop :=
  ∃ (J : ℕ) (f : Fin J → G) (H : Features d J → ℝ),
    (∃ C : ℝ, 1 ≤ C ∧ (∀ z, |H z| ≤ C) ∧
      ∀ z z', |H z - H z'| ≤ C * dist z z') ∧
    ∀ y, W y = H (features J f y)

end HTPair.Mx
