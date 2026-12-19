import FactorRealFiniteNorm

/-!
# The explicit Euler split into n+1 brackets

The first fields are translations and a homothety generator, extended
by a common cutoff. On the supported second inputs the sum of the
infinitesimal brackets is the original field, with exact coefficient one.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry.Data
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]

def collar (I : Type) [Fintype I] : ContDiffBump (0:Space I) :=
  ⟨3/2,2,by norm_num,by norm_num⟩

omit [DecidableEq I] in
lemma collar_one {x : Space I} (hx : ‖x‖ ≤ 3/2) : collar I x = 1 :=
  (collar I).one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hx)

omit [DecidableEq I] in
lemma collar_zero {x : Space I} (hx : 2 ≤ ‖x‖) : collar I x = 0 :=
  (collar I).zero_of_le_dist (by rw [dist_zero_right]; exact hx)

namespace Motion

variable (P : Motion I)

def first : Space I → Space I := (collar I : Space I → ℝ) • P.vector

omit [DecidableEq I] in
lemma first_smooth : ContDiff ℝ ∞ P.first := (collar I).contDiff.smul P.vector_smooth

omit [DecidableEq I] in
lemma first_support : WithinTwo P.first := by
  intro x hx
  change collar I x • P.vector x = 0
  rw [collar_zero hx.le,zero_smul]

omit [DecidableEq I] in
lemma first_eq (x : Space I) (hx : ‖x‖ ≤ 3/2) : P.first x = P.vector x := by
  change collar I x • P.vector x = P.vector x
  rw [collar_one hx,one_smul]

omit [DecidableEq I] in
lemma first_bound (x : Space I) : ‖P.first x‖ ≤ 3 := by
  by_cases hx : 2 < ‖x‖
  · rw [P.first_support x hx,norm_zero]; norm_num
  change ‖collar I x • P.vector x‖ ≤ 3
  rw [norm_smul,Real.norm_of_nonneg (collar I).nonneg]
  exact (mul_le_of_le_one_left (norm_nonneg _) (collar I).le_one).trans
    ((P.vector_bound x).trans (by linarith))

end Motion

/-- Finite family with all coefficient derivatives independent of the input. -/
structure Frame (I : Type) [Fintype I] (m : ℕ) where
  motion : Fin m → Motion I
  coeff : Fin m → Space I → ℝ
  smooth : ∀ i, ContDiff ℝ ∞ (coeff i)
  compact : ∀ i, HasCompactSupport (coeff i)
  split : ∀ f : Space I → Space I, ContDiff ℝ ∞ f → InnerSupport f →
    ∀ x, ∑ i, (motion i).bracket (coeff i • f) x = f x

namespace Euler

def radial (I : Type) [Fintype I] : Motion I := ⟨1,0,zero_le_one,le_rfl,by simp⟩

def translation (i : I) : Motion I := by
  refine ⟨0,-axis I i,le_rfl,zero_le_one,?_⟩
  rw [norm_neg,axis,← EuclideanSpace.basisFun_apply]
  exact (OrthonormalBasis.norm_eq_one ..).le

def motion : Option I → Motion I
  | none => radial I
  | some i => translation i

def scalar : Option I → Space I → ℝ
  | none => fun _ => 1
  | some i => fun x => x i

def factor (I : Type) [Fintype I] := ((Fintype.card I:ℝ)+1)⁻¹

def coeff (j : Option I) (x : Space I) := collar I x * (scalar j x * factor I)

omit [DecidableEq I] in
lemma scalar_smooth (j : Option I) : ContDiff ℝ ∞ (scalar j) := by
  cases j with
  | none => exact contDiff_const
  | some i => exact (show Space I →L[ℝ] ℝ from PiLp.proj 2 (fun _ : I => ℝ) i).contDiff

omit [DecidableEq I] in
lemma coeff_smooth (j : Option I) : ContDiff ℝ ∞ (coeff j) :=
  (collar I).contDiff.mul ((scalar_smooth j).mul contDiff_const)

omit [DecidableEq I] in
lemma coeff_compact (j : Option I) : HasCompactSupport (coeff j) :=
  HasCompactSupport.mul_right (f' := fun x => scalar j x * factor I) (collar I).hasCompactSupport

omit [DecidableEq I] in
lemma uncut (j : Option I) {f : Space I → Space I} (h : InnerSupport f) :
    coeff j • f = scalar j • (factor I • f) := by
  funext x
  change (collar I x * (scalar j x * factor I)) • f x =
    scalar j x • (factor I • f x)
  by_cases hx : ‖x‖ ≤ 3/2
  · rw [collar_one hx,one_mul,mul_smul]
  · rw [h x (by linarith),smul_zero,smul_zero,smul_zero]

lemma translation_bracket (i : I) {F : Space I → Space I} (hf : ContDiff ℝ ∞ F)
    (x : Space I) :
    (motion (some i)).bracket (scalar (some i) • F) x =
      F x + x i • fderiv ℝ F x (axis I i) := by
  let L : Space I →L[ℝ] ℝ := PiLp.proj 2 (fun _ : I => ℝ) i
  have ha : L (axis I i) = 1 := by
    change axis I i i = 1
    simp [axis]
  change (0:ℝ) • _ - fderiv ℝ ((⇑L) • F) x ((0:ℝ) • x + -axis I i) = _
  rw [zero_smul,zero_smul,zero_add,map_neg,zero_sub,neg_neg,
    fderiv_smul L.hasFDerivAt.differentiableAt (hf.differentiable (by simp) x),
    add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,L.hasFDerivAt.fderiv,ha,one_smul,
    add_comm]
  rfl

lemma radial_bracket (F : Space I → Space I) (x : Space I) :
    (motion (none : Option I)).bracket (scalar (none : Option I) • F) x = F x - fderiv ℝ F x x := by
  have he : scalar (none : Option I) • F = F := by
    funext z
    change (1:ℝ) • F z = F z
    exact one_smul _ _
  rw [he]
  change (1:ℝ) • F x - fderiv ℝ F x ((1:ℝ) • x + 0) = _
  rw [one_smul,one_smul,add_zero]

theorem split (f : Space I → Space I) (hf : ContDiff ℝ ∞ f) (hs : InnerSupport f)
    (x : Space I) : ∑ j : Option I, (motion j).bracket (coeff j • f) x = f x := by
  let F := factor I • f
  have hF : ContDiff ℝ ∞ F := hf.const_smul (factor I)
  simp_rw [uncut _ hs]
  change ∑ j : Option I, (motion j).bracket (scalar j • F) x = f x
  rw [Fintype.sum_option,radial_bracket]
  simp_rw [translation_bracket _ hF]
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ]
  have he : ∑ i, x i • fderiv ℝ F x (axis I i) = fderiv ℝ F x x := by
    simp_rw [← map_smul]
    rw [← map_sum,axis_sum]
  rw [he]
  change F x - fderiv ℝ F x x + (Fintype.card I • F x + fderiv ℝ F x x) = f x
  calc
    _ = ((Fintype.card I:ℝ)+1) • F x := by rw [add_smul,one_smul,Nat.cast_smul_eq_nsmul ℝ]; abel
    _ = f x := smul_inv_smul₀ (by positivity : (Fintype.card I:ℝ)+1 ≠ 0) _

def frame (I : Type) [Fintype I] [DecidableEq I] : Frame I (Fintype.card I+1) := by
  let e : Fin (Fintype.card I+1) ≃ Option I :=
    (Fintype.equivFinOfCardEq (Fintype.card_option (α:=I))).symm
  exact ⟨motion ∘ e,coeff ∘ e,fun i => coeff_smooth (e i),fun i => coeff_compact (e i),
    fun f hf hs x => (e.sum_comp (fun j => (motion j).bracket (coeff j • f) x)).trans
      (split f hf hs x)⟩

end Euler
end HaefligerThurston.Factor.Concrete
