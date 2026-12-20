import Uniform.Compare
import PlainCompare

/-! # Moving connectivity and boundary extension across the two comparisons -/
noncomputable section
namespace RegularityProfile
open scoped Topology

def Through (X : Type) [TopologicalSpace X] (k : ℕ) : Prop :=
  ∀ x : X, ∀ i : ℕ, i ≤ k → Subsingleton (π_ i X x)

def Fill (X : Type) [TopologicalSpace X] (k : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ k →
    ∀ f : C(↥(Metric.sphere (0 : E (i+1)) 1),X),
      ∃ g : C(↥(Metric.closedBall (0 : E (i+1)) 1),X),
        ∀ z : ↥(Metric.sphere (0 : E (i+1)) 1),
          g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩ = f z

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem carry_through (e : X ≃ₜ Y) {k : ℕ} (h : Through Y k) : Through X k := by
  intro x i hi
  exact (PlainHaefliger.onHomotopy e x i).subsingleton_congr.mpr (h (e x) i hi)

theorem carry_fill (e : X ≃ₜ Y) {k : ℕ} (h : Fill Y k) : Fill X k := by
  intro i hi f
  let u : C(X,Y) := ⟨e,e.continuous⟩
  let v : C(Y,X) := ⟨e.symm,e.symm.continuous⟩
  obtain ⟨g,hg⟩ := h i hi (u.comp f)
  exact ⟨v.comp g,fun z => (congrArg e.symm (hg z)).trans (e.symm_apply_apply (f z))⟩

theorem compare_orders (P : ∀ r : ℕ∞, 1 ≤ r → Prop)
    (good : P ⊤ le_top)
    (finite_iff : ∀ d : ℕ, P ↑(d+1 : ℕ) (finite d).pos ↔ d+1 = 1)
    (r : ℕ∞) (hr : 1 ≤ r) :
    P r hr ↔ r = 1 ∨ r = ⊤ := by
  cases r using ENat.recTopCoe with
  | top => exact iff_of_true good (.inr rfl)
  | coe d =>
    cases d with
    | zero => norm_num at hr
    | succ d =>
      refine (finite_iff d).trans ?_
      have htop : (↑(d+1 : ℕ) : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top _
      rw [or_iff_left htop]
      exact (ENat.natCast_inj (a := d+1) (b := 1)).symm

end RegularityProfile
