import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite partition for the fragmented affine expansion

The smooth nonnegative cutoffs cover the ball of radius 5/4. The
boundary patches have centers of norm one. An explicit margin survives
both the support enlargement and a displacement bounded by δ/8.
-/

noncomputable section
namespace HaefligerThurston.Factor.Geometry
open Set Metric
open scoped RealInnerProductSpace ContDiff Manifold

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def patch (p : X) := {x : X |
  (p = 0 ∧ ‖x‖ < 7/8) ∨ (‖p‖ = 1 ∧ 3/4 < ⟪x,p⟫ ∧ ‖x‖ < 2)}

lemma patch_open (p : X) : IsOpen (patch p) := by
  have h (P : Prop) : IsOpen { _x : X | P } := by
    by_cases hp : P <;> simp [hp]
  simp only [patch, ofPred_or, ofPred_and]
  exact ((h _).inter (isOpen_lt continuous_norm continuous_const)).union
    ((h _).inter ((isOpen_lt continuous_const (continuous_id.inner continuous_const)).inter
      (isOpen_lt continuous_norm continuous_const)))

lemma patch_cover : closedBall (0:X) (5/4) ⊆ ⋃ p, patch p := by
  intro x hx
  rw [mem_closedBall,dist_zero_right] at hx
  by_cases h : ‖x‖ < 7/8
  · exact mem_iUnion.mpr ⟨0,Or.inl ⟨rfl,h⟩⟩
  have he : 0 < ‖x‖ := by linarith
  refine mem_iUnion.mpr ⟨‖x‖⁻¹ • x, Or.inr ⟨?_,?_,by linarith⟩⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ ‖x‖⁻¹), inv_mul_cancel₀ he.ne']
  · rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
      show ‖x‖⁻¹ * ‖x‖^2 = ‖x‖ by field_simp]
    linarith

theorem finite_partition (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] :
    ∃ (m : ℕ) (p : Fin m → X) (ρ : Fin m → X → ℝ),
      (∀ i, ContDiff ℝ ∞ (ρ i)) ∧ (∀ i x, 0 ≤ ρ i x) ∧
      (∀ x, ∑ i, ρ i x ≤ 1) ∧ (∀ x, ‖x‖ ≤ 5/4 → ∑ i, ρ i x = 1) ∧
      ∀ i, tsupport (ρ i) ⊆ patch (p i) := by
  obtain ⟨P,hP⟩ := (isCompact_closedBall (0:X) (5/4)).elim_finite_subcover
    patch patch_open patch_cover
  let m := Fintype.card P
  let e : Fin m ≃ P := (Fintype.equivFin P).symm
  let p := fun i => (e i).val
  have hc : closedBall (0:X) (5/4) ⊆ ⋃ i, patch (p i) := by
    intro x hx
    obtain ⟨z,hz,hmem⟩ := mem_iUnion₂.mp (hP hx)
    refine mem_iUnion.mpr ⟨e.symm ⟨z,hz⟩, ?_⟩
    simpa only [p, e.apply_symm_apply] using hmem
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,X)
    isClosed_closedBall (fun i => patch (p i)) (fun i => patch_open _) hc
  refine ⟨m,p,fun i => ⇑(ρ i),fun i => (ρ i).contMDiff.contDiff,ρ.nonneg,?_,?_,hρ⟩
  · intro x; simpa only [finsum_eq_sum_of_fintype] using ρ.sum_le_one x
  · intro x hx
    have hx' : x ∈ closedBall (0:X) (5/4) := by rwa [mem_closedBall,dist_zero_right]
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hx'

def expand (δ : ℝ) (p x : X) := (1+δ) • x - (4*δ) • p

lemma boundary_margin {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1/64) {p y : X}
    (hp : ‖p‖ = 1) (hy : ‖y‖ ≤ 1 + δ/4) (hi : 2/3 ≤ ⟪y,p⟫) :
    ‖expand δ p y‖ ≤ 1-δ := by
  have h1 : ‖(1+δ) • y‖ ≤ 1+4*δ/3 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 1+δ)]
    apply (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 1+δ)).trans
    nlinarith
  have h2 : 8*δ/3 ≤ ⟪(1+δ) • y,(4*δ) • p⟫ := by
    rw [real_inner_smul_left,real_inner_smul_right]
    nlinarith [mul_le_mul_of_nonneg_left hi
      (show 0 ≤ (1+δ)*(4*δ) by positivity)]
  have h3 : ‖(4*δ) • p‖ = 4*δ := by
    rw [norm_smul, hp, mul_one, Real.norm_of_nonneg (by positivity : 0 ≤ 4*δ)]
  apply (sq_le_sq₀ (norm_nonneg _) (by linarith : 0 ≤ 1-δ)).mp
  rw [expand,norm_sub_sq_real,h3]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]

theorem margin {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1/64) {p x u : X}
    (hx : x ∈ patch p) (hb : ‖x‖ ≤ 1 + δ/8) (hu : ‖u‖ ≤ δ/8) :
    ‖expand δ p (x+u)‖ ≤ 1-δ := by
  rcases hx with ⟨rfl,hx⟩ | ⟨hp,hi,_⟩
  · rw [expand, smul_zero, sub_zero, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ 1+δ)]
    have hy : ‖x+u‖ ≤ 1-2*δ := by linarith [norm_add_le x u]
    apply (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 1+δ)).trans
    nlinarith
  · apply boundary_margin hd hd' hp
    · linarith [norm_add_le x u]
    · rw [inner_add_left]
      have h := (abs_le.mp (abs_real_inner_le_norm u p)).1
      rw [hp] at h
      linarith

end HaefligerThurston.Factor.Geometry
