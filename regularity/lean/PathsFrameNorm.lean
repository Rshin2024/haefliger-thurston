import PathsOutput
import FourierSlotLevels

/-!
# Sharp operator bounds for the full nested compression

Decode a complementary multiplier by taking the pointwise square
root of B²−f². The two decoded squares sum to B² times identity.
This proves the exact contraction bound and gives the same bound
on each bounded-ratio change of frame.
-/

noncomputable section
namespace HaefligerThurston.Paths.Spectrum
open Real
open scoped Classical RealInnerProductSpace

variable {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {vs : List (Space E)} {f g : Space E → ℝ} {B : ℝ}
  {V : I → Space E} {xs : List I} {x y : Chart I E} {l r : ℝ}

lemma inner_decode (a : vs.Pairwise (· ≤ ·)) (h : Step vs f) (u v : E) :
    ⟪decode f u,v⟫ = ⟪u,decode f v⟫ := by
  apply h.induction a
  · intro W _ c
    rw [map_smul,decode_chi,smul_apply,smul_apply,real_inner_smul_left,
      real_inner_smul_right,W.inner_starProjection_left_eq_right]
  intro f g b c
  rw [map_add,add_apply,add_apply,inner_add_left,inner_add_right,b,c]

lemma square_decode (a : vs.Pairwise (· ≤ ·)) (h : Step vs f) (u : E) :
    ‖decode f u‖^2 = ⟪u,decode (f*f) u⟫ := by
  rw [← real_inner_self_eq_norm_sq,inner_decode a h,decode_mul a h h,mul_apply_eq_comp]

lemma op_bound (a : vs.Pairwise (· ≤ ·)) (h : Step vs f) (b : ∀ U, |f U| ≤ B) :
    ‖decode f‖ ≤ B := by
  have y := (abs_nonneg _).trans (b ⊤)
  let g : Space E → ℝ := fun U => √(B^2 - (f U)^2)
  have v : Step vs g := h.function (fun t => √(B^2-t^2))
  have e : f*f+g*g=B^2 • (1 : Space E → ℝ) := by
    funext U
    have s : (f U)^2 ≤ B^2 := by
      rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (b _) _
    rw [Pi.add_apply,Pi.mul_apply,Pi.mul_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,
      ← sq,← sq]
    unfold g
    rw [Real.sq_sqrt (sub_nonneg.mpr s)]
    ring
  apply ContinuousLinearMap.opNorm_le_bound _ y
  intro z
  have w : ‖decode f z‖^2+‖decode g z‖^2=(B*‖z‖)^2 := by
    rw [square_decode a h,square_decode a v,← inner_add_right,← add_apply,← map_add,e,map_smul,
      decode_one,smul_apply,one_apply_eq_self,real_inner_smul_right,real_inner_self_eq_norm_sq,
      mul_pow]
  nlinarith [mul_nonneg y (norm_nonneg z),sq_nonneg ‖decode g z‖]

lemma VertexData.contraction (h : VertexData V xs l r x) :
    ‖(frame x).toContinuousLinearMap‖ ≤ 1 := by
  rw [frame_to h.realized,shrink]
  refine op_bound h.flag (h.profile.function (fun t => exp (-t))) ?_
  intro U
  rw [abs_of_pos (exp_pos _),exp_le_one_iff]
  exact neg_nonpos.mpr (h.uniform _).1

lemma VertexData.reverse_cost (h : VertexData V xs l r x) :
    ‖(frame x).symm.toContinuousLinearMap‖ ≤ exp r := by
  rw [frame_from h.realized,enlarge]
  refine op_bound h.flag (h.profile.function exp) ?_
  intro U;rw [abs_of_pos (exp_pos _),exp_le_exp];exact (h.uniform _).2

lemma VertexData.size (h : VertexData V xs l r x) (z : E) : ‖frame x z‖ ≤ ‖z‖ :=
  ((frame x).toContinuousLinearMap.le_opNorm z).trans
    (mul_le_of_le_one_left (norm_nonneg _) h.contraction)

lemma VertexData.fixed (h : VertexData V xs l r x) {z : E}
    (t : ∀ v ∈ V x.owner, ⟪z,v⟫ = 0) : (frame x).symm z = z := by
  apply ext_inner_right ℝ
  intro v
  have e := t _ (h.motion v).2
  rw [frame_inverse h.realized,enlarge,inner_sub_right,sub_eq_zero] at e
  rw [frame_inverse h.realized,enlarge,inner_decode h.flag (h.profile.function exp),e]

lemma VertexData.direction (h : VertexData V xs l r x) {u : E} (b : u∈block x) (z : E) :
    ⟪u,frame x z⟫ = exp (-lambda x)*⟪u,z⟫ := by
  have e (v : E) : ⟪u,(block x).starProjection v⟫ = ⟪u,v⟫ := by
    rw [← Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr b]
  rw [←e (frame x z),h.compress,real_inner_smul_right,e]

lemma EdgeData.direct (d : EdgeData V xs l r x y) :
    ‖(ratio x y).toContinuousLinearMap‖ ≤ exp (xs.length:ℝ) := by
  change ‖(frame y).toContinuousLinearMap * (frame x).symm.toContinuousLinearMap‖ ≤ _
  rw [frame_to d.finish.realized,frame_from d.start.realized,
    ratio_eq d.start.flag d.start.profile d.finish.profile]
  apply op_bound d.start.flag ((d.start.profile.pair d.finish.profile (· - ·)).function exp)
  intro U;rw [abs_of_pos (exp_pos _),exp_le_exp];exact (abs_le.mp (d.distance U)).2

lemma EdgeData.inverse (d : EdgeData V xs l r x y) :
    ‖(ratio x y).symm.toContinuousLinearMap‖ ≤ exp (xs.length:ℝ) := by
  change ‖(frame x).toContinuousLinearMap * (frame y).symm.toContinuousLinearMap‖ ≤ _
  rw [frame_to d.start.realized,frame_from d.finish.realized,
    ratio_eq d.finish.flag d.finish.profile d.start.profile]
  apply op_bound d.finish.flag ((d.finish.profile.pair d.start.profile (· - ·)).function exp)
  intro U;rw [abs_of_pos (exp_pos _),exp_le_exp]
  linarith [(abs_le.mp (d.distance U)).1]

end HaefligerThurston.Paths.Spectrum
