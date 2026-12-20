import Orbit.VLowMatrix
import Orbit.VRow

/-! Low-row energy of a column selected by an orbitwise contraction. -/

noncomputable section
namespace HTOrbit.V.Rows
open MeasureTheory
open scoped ENNReal Classical

variable {G J : Type} [Group G] [Countable G] {s : Space G} {K : J → s.X → G → ℝ}
    (h : Rows s K) (j : J) (E : Set s.X)

/-- Column energy with rows based in the exceptional set discarded. -/
def lowCost (P : ∀ x : s.X, H (s.O x) →L[ℝ] H (s.O x)) (x : s.X) : ℝ≥0∞ :=
  ∑' u : s.O x, if s.T u.val x ∈ E then 0 else
    ENNReal.ofReal ((inner ℝ (h.row j x u) (P x (δ (s.o x)))) ^ 2)

theorem lowCost_finite (P : ∀ x : s.X, H (s.O x) →L[ℝ] H (s.O x))
    (x : s.X) {C : ℝ} (hcost : h.lowCost j E P x ≤ ENNReal.ofReal C) (hC : 0 ≤ C)
    (F : Finset (s.O x)) (hF : ∀ u ∈ F, s.T u.val x ∉ E) :
    (∑ u ∈ F, (inner ℝ (h.row j x u) (P x (δ (s.o x)))) ^ 2) ≤ C :=
  low_sum_finite (fun u => inner ℝ (h.row j x u) (P x (δ (s.o x))))
    (fun u => s.T u.val x ∈ E) hcost hC F hF

variable {P : ∀ x : s.X, H (s.O x) →L[ℝ] H (s.O x)}

private theorem low_meas (a b : G) :
    Measurable (fun x => h.row j x (s.rep x a) (s.rep x b)) := by
  simp only [h.row_apply]
  exact h.kernel_meas j a b

private theorem low_reb (x : s.X) (g : G) (a b : s.O x) :
    h.row j (s.T g x) (s.reb x g a) (s.reb x g b) = h.row j x a b := by
  rw [h.row_apply, h.row_apply, h.kernel_reb]

theorem lowCost_meas (hE : MeasurableSet E) (hP : Square s P) :
    Measurable (h.lowCost j E P) :=
  s.meas_tsum (fun x u => lowEntry s (h.row j) P E x u (s.o x))
    fun a => lowEntry_meas E hE (h.low_meas j) hP a 1

/-- The same low-row envelope bounds the integral for every contraction. -/
theorem lowCost_bound (hE : MeasurableSet E) (w : s.X → ℝ)
    (hbound : ∀ x ∉ E, ∀ D : Finset G, s.ValidFin x D → (∑ a ∈ D, (K j x a)^2) ≤ w x)
    (hP : Square s P) (hcon : ∀ x, ‖P x‖ ≤ 1) :
    (∫⁻ x, h.lowCost j E P x ∂s.μ) ≤ ∫⁻ x, ENNReal.ofReal (w x) ∂s.μ :=
  lowEntry_integral E hE (h.low_meas j) (h.low_reb j) hP hcon w
    fun x hx => h.norm_row_le j x (hbound x hx)

end HTOrbit.V.Rows
