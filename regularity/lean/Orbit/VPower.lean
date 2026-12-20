import Orbit.VTruncDef
import Orbit.ATrace
import Orbit.BScaled
import Orbit.VHigh

/-! # One family of compatible approximations to the selected column -/

noncomputable section
namespace HTOrbit.V.Trunc
open MeasureTheory Filter
open scoped ENNReal Topology

variable {G J : Type} [Group G] [Countable G]
    {s : Space G} {K : J → s.X → G → ℝ}
    {S : Set s.X} {E : J → Set s.X} (b : Trunc s K S E)

def U (m : ℕ) (x : s.X) : H (s.O x) →L[ℝ] H (J × s.O x) :=
  scaled (b.B m x) (b.R m)

def P (m : ℕ) (x : s.X) : H (s.O x) →L[ℝ] H (s.O x) :=
  iterate (b.U m x) (budget (b.R m) m)

def vec (m : ℕ) (x : s.X) : H (s.O x) :=
  b.P m x (δ (s.o x))

def loss (m : ℕ) (x : s.X) : ℝ≥0∞ :=
  ENNReal.ofReal (1 - b.vec m x (s.o x))

theorem U_norm (m : ℕ) (x : s.X) : ‖b.U m x‖ ≤ 1 :=
  scaled_contract (b.ge m) (b.norm m x)

theorem U_compat (m : ℕ) : Compatible s (b.U m) where
  meas j a c := (measurable_const (a := (b.R m)⁻¹)).mul ((b.compat m).meas j a c)
  equiv x h j a c := congrArg (fun t : ℝ => (b.R m)⁻¹ * t) ((b.compat m).equiv x h j a c)

theorem P_norm (m : ℕ) (x : s.X) : ‖b.P m x‖ ≤ 1 :=
  iterate_contract (b.U_norm m x) _

theorem vec_norm (m : ℕ) (x : s.X) : ‖b.vec m x‖ ≤ 1 :=
  (iterate_apply_le (b.U_norm m x) _ (δ (s.o x))).trans (norm_δ _).le

theorem vec_support (m : ℕ) (x : s.X) (hx : x ∈ S) (a : s.O x)
    (ha : s.T a.val x ∉ S) : b.vec m x a = 0 := by
  have hne : a ≠ s.o x := by
    rintro rfl
    exact ha (by rw [s.o_val, s.T_one]; exact hx)
  rw [vec, P, ← inner_δ, iterate_selfadjoint]
  unfold U
  rw [scaled_zero _ _ _ (b.col m x a ha), inner_δ, δ_apply, ite_eq_right hne]

theorem vec_decay (x : s.X) :
    Tendsto (fun m => ‖b.B m x (b.vec m x)‖) atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  exact squeeze_zero (fun _ => norm_nonneg _) (fun m =>
    scaled_decay (b.ge m) (b.norm m x) m (norm_δ (s.o x))) ht.inv_tendsto_atTop

variable [Countable J]

theorem P_square (m : ℕ) : Square s (b.P m) :=
  (b.U_compat m).iterate _

theorem loss_meas (m : ℕ) : Measurable (b.loss m) :=
  (measurable_const.sub ((b.P_square m).meas 1 1)).ennreal_ofReal

theorem loss_bound (hE : ∀ j, MeasurableSet (E j)) (m : ℕ) :
    (∫⁻ x, b.loss m x ∂s.μ) ≤ 2 * ∑' j, s.μ (E j) := by
  refine trace_bound (b.U_compat m) (b.U_norm m) E hE ?_ _
  intro x w j a ha
  change (b.R m)⁻¹ * (b.B m x w (j,a)) = 0
  rw [b.row m x w j a ha, mul_zero]

theorem annihilate (h : Rows s K) (x : s.X) (hx : x ∈ S)
    (j : J) (a : s.O x) (ha : s.T a.val x ∈ E j) :
    Tendsto (fun m => inner ℝ (h.row j x a) (b.vec m x)) atTop (𝓝 0) :=
  high_limit h b x (fun m => b.vec m x) (fun m => b.vec_norm m x)
    (fun m => b.vec_support m x hx) (b.vec_decay x) j a ha

end HTOrbit.V.Trunc
