import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Charts and scaling for the geometric slots
Each chart acts on the whole normed space. The exact change of a displacement
jet uses only the translations and the two scalar multiplications.
-/

noncomputable section
namespace Critical.Pack
open Set Metric
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {l a b p R C : ℝ} {z : E} {j k r : ℕ}

def chart (z : E) (a : ℝ) (ha : 0 < a) : Equiv.Perm E where
  toFun x := z + a • (x - z)
  invFun x := z + a⁻¹ • (x - z)
  left_inv x := by
    dsimp only
    rw [add_sub_cancel_left, inv_smul_smul₀ ha.ne', add_sub_cancel]
  right_inv x := by
    dsimp only
    rw [add_sub_cancel_left, smul_inv_smul₀ ha.ne', add_sub_cancel]

@[simp] theorem chart_apply (ha : 0 < a) (z x : E) :
    chart z a ha x = z + a • (x-z) := rfl

@[simp] theorem chart_symm_apply (ha : 0 < a) (z x : E) :
    (chart z a ha).symm x = z + a⁻¹ • (x-z) := rfl

def frame (z : E) (l : ℝ) (hl : 0 < l) (j : ℕ) : Equiv.Perm E :=
  chart z (l^j) (pow_pos hl _)

@[simp] theorem frame_apply (hl : 0 < l) (z : E) (j : ℕ) (x : E) :
    frame z l hl j x = z + l^j • (x-z) := rfl

@[simp] theorem frame_zero (z : E) (hl : 0 < l) : frame z l hl 0 = 1 := by
  ext x
  simp [Equiv.Perm.one_apply]

theorem frame_succ (hl : 0 < l) (z : E) (j : ℕ) (x : E) :
    chart z l hl (frame z l hl j x) = frame z l hl (j+1) x := by
  rw [chart_apply, frame_apply, add_sub_cancel_left, frame_apply, smul_smul, pow_succ']

def slot (z : E) (l : ℝ) (hl : 0 < l) (R : ℝ) (j : ℕ) : Set E :=
  (frame z l hl j) '' closedBall 0 R

theorem mem_slot_iff (hl : 0 < l) (z x : E) (j : ℕ) :
    x ∈ slot z l hl R j ↔ (frame z l hl j).symm x ∈ closedBall 0 R := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [Equiv.symm_apply_apply]
  · intro hx
    exact ⟨_, hx, Equiv.apply_symm_apply _ _⟩

theorem closed_slot (hl : 0 < l) (z : E) (R : ℝ) (j : ℕ) :
    IsClosed (slot z l hl R j) := by
  have f : Continuous ((frame z l hl j).symm : E → E) :=
    continuous_const.add ((continuous_id.sub continuous_const).const_smul _)
  rw [show slot z l hl R j = (frame z l hl j).symm ⁻¹' closedBall 0 R from
    Set.ext fun x => mem_slot_iff hl z x j]
  exact isClosed_closedBall.preimage f

theorem slot_radial (hl : 0 < l) {x : E} (hx : x ∈ slot z l hl R j) :
    l^j * (‖z‖ - R) ≤ ‖x-z‖ ∧ ‖x-z‖ ≤ l^j * (‖z‖ + R) := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [mem_closedBall, dist_zero_right] at hy
  rw [frame_apply, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (pow_pos hl j).le,
    ← norm_sub_rev z y]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith [norm_sub_norm_le z y]) (pow_pos hl j).le,
    mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add_right hy _)) (pow_pos hl j).le⟩

theorem slot_subset (hl : 0 < l) (hl' : l ≤ 1) (hR : 0 ≤ R) (z : E) (j : ℕ) :
    slot z l hl R j ⊆ closedBall z (‖z‖ + R) := by
  intro x hx
  rw [mem_closedBall, dist_eq_norm]
  exact (slot_radial hl hx).2.trans (mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ hl.le hl'))

theorem disjoint_of_lt (hl : 0 < l) (hl' : l ≤ 1) (hR : 0 ≤ R)
    (hs : l * (‖z‖ + R) < ‖z‖ - R) {i j : ℕ} (h : i < j) :
    Disjoint (slot z l hl R i) (slot z l hl R j) := by
  rw [Set.disjoint_left]
  intro x hi hj
  have hu := (slot_radial hl hj).2.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one hl.le hl' (show i+1 ≤ j from h)) (by positivity))
  rw [pow_succ, mul_assoc] at hu
  exact (not_lt_of_ge ((slot_radial hl hi).1.trans hu))
    (mul_lt_mul_of_pos_left hs (pow_pos hl i))

theorem slots_disjoint (hl : 0 < l) (hl' : l ≤ 1) (hR : 0 ≤ R)
    (hs : l * (‖z‖ + R) < ‖z‖ - R) :
    Pairwise (fun i j => Disjoint (slot z l hl R i) (slot z l hl R j)) := by
  intro i j h
  rcases lt_or_gt_of_ne h with h|h
  · exact disjoint_of_lt hl hl' hR hs h
  · exact (disjoint_of_lt hl hl' hR hs h).symm

theorem exists_center (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (hl : l < 1) (R : ℝ) : ∃ z : E, l * (‖z‖ + R) < ‖z‖ - R := by
  obtain ⟨z,hz⟩ := NormedSpace.exists_lt_norm ℝ E ((l*R+R)/(1-l))
  refine ⟨z,?_⟩
  linarith [(div_lt_iff₀ (by linarith : 0 < 1-l)).mp hz]

def zoom (z : E) (a : ℝ) (u : E → E) (x : E) := a • u (z + a⁻¹ • (x-z))

theorem zoom_contDiff {u : E → E} (hu : ContDiff ℝ r u) (z : E) (a : ℝ) :
    ContDiff ℝ r (zoom z a u) :=
  (hu.comp (contDiff_const.add ((contDiff_id.sub contDiff_const).const_smul _))).const_smul _

theorem zoom_norm {u : E → E} (hu : ContDiff ℝ k u) (ha : 0 < a) (z x : E) :
    ‖iteratedFDeriv ℝ k (zoom z a u) x‖ =
      a * ((a⁻¹)^k * ‖iteratedFDeriv ℝ k u ((chart z a ha).symm x)‖) := by
  let f := fun y : E => u (z+y)
  have hf : ContDiff ℝ k f := hu.comp (contDiff_const.add contDiff_id)
  have hg : ContDiff ℝ k (fun y : E => f (a⁻¹ • (y-z))) :=
    hf.comp ((contDiff_id.sub contDiff_const).const_smul _)
  change ‖iteratedFDeriv ℝ k (a • (fun y : E => f (a⁻¹ • (y-z)))) x‖ = _
  rw [iteratedFDeriv_const_smul_apply hg.contDiffAt,
    iteratedFDeriv_comp_sub (𝕜:=ℝ) (f:=fun y => f (a⁻¹ • y)) k z x,
    iteratedFDeriv_comp_const_smul _ hf, norm_smul, norm_smul, Real.norm_of_nonneg ha.le,
    Real.norm_of_nonneg (pow_pos (inv_pos.mpr ha) _).le]
  unfold f
  rw [iteratedFDeriv_comp_add_left]
  rfl

/-- The worst amplification occurs in order r. This includes order zero. -/
theorem scale_le (hl : 0 < l) (hl' : l ≤ 1) (hr : 1 ≤ r) (hp : 0 ≤ p)
    (hC : 0 ≤ C) (hk : k ≤ r) (j : ℕ) :
    l^j * (((l^j)⁻¹)^k * (C * p^j)) ≤ C * (p / l^(r-1))^j := by
  have hpow : 1 ≤ (l^j)⁻¹ :=
    (one_le_inv₀ (pow_pos hl j)).2 (pow_le_one₀ hl.le hl')
  calc
    _ ≤ l^j * (((l^j)⁻¹)^r * (C * p^j)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hpow hk) (by positivity)) (by positivity)
    _ = _ := by
      have he : ((l^j)⁻¹)^r = ((l^j)⁻¹)^(r-1) * (l^j)⁻¹ := by
        rw [← pow_succ, Nat.sub_add_cancel hr]
      rw [div_pow, ← pow_mul, Nat.mul_comm (r-1) j, pow_mul, he, inv_pow]
      field_simp

/-- Uniform bounds, including the 0th derivative of the field. -/
def Size (r : ℕ) (C : ℝ) (u : E → E) : Prop :=
  ∀ k : ℕ, k ≤ r → ∀ x, ‖iteratedFDeriv ℝ k u x‖ ≤ C

theorem zoom_size {u : E → E} (hu : ContDiff ℝ r u)
    (hl : 0 < l) (hl' : l ≤ 1) (hr : 1 ≤ r) (hp : 0 ≤ p) (hC : 0 ≤ C)
    (hs : Size r (C*p^j) u) (z : E) :
    Size r (C * (p / l^(r-1))^j) (zoom z (l^j) u) := by
  intro k hk x
  rw [zoom_norm (hu.of_le (by exact_mod_cast hk)) (pow_pos hl _)]
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hs k hk _) (by positivity)) (by positivity)).trans
    (scale_le hl hl' hr hp hC hk j)

end Critical.Pack
