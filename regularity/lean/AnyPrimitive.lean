import AnyStep
import AnyLimitIteration
import NearbyTraces
import FactorRealConclusion

/-! In every Euclidean dimension n ≥ 2, a locally normalized two-cocycle
with its law valid in a fixed C¹ ball has a primitive near the identity
on each bounded support set. No topology on the values is used. -/
noncomputable section
namespace HaefligerThurston.Dimension
open HaefligerThurston.Rapid HaefligerThurston.Evaluation.Slots MeasureTheory
open HaefligerThurston.Shifts
variable {dim : ℕ}

theorem programs (μ : Measure (DimSpace dim)) [μ.IsAddHaarMeasure] (m : ℕ) :
    Nonempty (Program μ m) := by
  obtain ⟨T⟩ := exists_template (Fin (dim+2)) (by norm_num : (0:ℝ) < 1/4)
    (by norm_num : (1/4:ℝ) < 1/2) (by norm_num : (1/2:ℝ) < 3/4) (by decide : 4 < 800)
  obtain ⟨J,_,⟨P⟩⟩ := Collar.Sobolev.both_of_low (Factor.Concrete.low_frequency μ)
  exact from_template μ T (by norm_num) P m

theorem all_replacements (dim : ℕ) : Rapid.Rewrites (DimSpace dim) 2 := by
  intro m q
  obtain ⟨P⟩ := programs (volume : Measure (DimSpace dim)) m
  have e := P.rewritten q
  simpa only [Nat.cast_ofNat] using e

theorem primitive {A : Type} [AddCommGroup A] {ε : ℝ}
    {c : DimGroup dim → DimGroup dim → A} (h : Nearby.Law ε c) :
    ∃ f : DimGroup dim → A, ∀ b : ℕ, ∃ m, ∀ x ∈ (Rapid.scale (DimSpace dim)).U b m,
      ∀ y ∈ (Rapid.scale (DimSpace dim)).U b m,
        f (x*y) = f x + f y + c x y := by
  have hn : 2 ≤ Module.finrank ℝ (DimSpace dim) := by
    rw [finrank_euclideanSpace,Fintype.card_fin];omega
  exact Nearby.primitive hn (all_replacements dim) h

end HaefligerThurston.Dimension
