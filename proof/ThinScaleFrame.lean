import ThinScaleMotion

/-!
# Exact first and last formulas for the direction-dependent frame

The terminal neighborhood cost includes the inverse shrinking factor
as well as the transverse functional. The support of the frame change
itself has no passive cutoff.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal.Direction
open Rapid Real Set Filter Metric
open HaefligerThurston.ThinArray.Internal.Positive (clip clip_le)

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a b : Weight I} {d : I → ℝ} (V : Direction a D) (h : Positive a d) (B : Gap a b)

def track : Track a b D := ⟨B,V.vector,V.unit⟩

def tilt (h : Positive a d) (B : Gap a b)
    (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :=
  V.chart P (Line.finalChart h B.collar.val)

lemma tilt_cost (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Cost B.collar.val (V.tilt h B P) :=
  V.cost P B.collar.nonneg B.collar.faster.eventually_le
    (Line.regular_final h B.collar.nonneg B.collar.faster.eventually_le)

lemma tilt_boxes (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Boxes B.collar B.collar (V.tilt h B P) := by
  intro R hr
  refine ⟨R+1,by positivity,Eventually.of_forall (fun i z hz => ?_)⟩
  apply box_slack (B.collar.nonneg i) hz
  rw [dist_eq_norm,tilt,chart_apply,moveAt,add_sub_cancel_left,norm_smul,Prod.norm_def,
    V.unit,norm_zero,max_eq_left zero_le_one,mul_one,Real.norm_eq_abs]
  exact Line.final_move h _ _ _

omit [NormedSpace ℝ P] in
include h in
lemma narrow_coordinate :
    ∀ᶠ i in cofinite, ∀ z ∈ (V.track B).strip P i,
      |exp (B.collar.val i) * V.level i z.1| ≤ clip d⁻¹ i / 4 := by
  have m := V.bound.mul h.inv.clipped.inverse
  have e := moderate_exp m a.proper (B.fast.trans B.collar.faster)
  filter_upwards [e] with i hi
  intro z hz
  let T := V.track B
  have hp := h.inv.clipped.pos i
  have hk : ‖V.level i‖ ≤ T.count i * clip d⁻¹ i := by
    rw [← div_le_iff₀ hp,div_eq_mul_inv]
    exact hi.trans (T.count_low _)
  have hδ : ‖z.1‖ ≤ T.spacing i/4 := hz
  rw [abs_mul,abs_of_pos (exp_pos _),← Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_left (((V.level i).le_opNorm z.1).trans
    (mul_le_mul hk hδ (norm_nonneg _) (by positivity))) (exp_pos _).le).trans
  have ht : exp (B.collar.val i) * ((T.count i:ℝ) * T.spacing i) = 1 := by
    rw [T.finish]
    change exp (B.collar.val i) * exp (-B.collar.val i) = 1
    rw [← exp_add,add_neg_cancel,exp_zero]
  calc
    _ = (exp (B.collar.val i) * ((T.count i:ℝ) * T.spacing i)) * (clip d⁻¹ i / 4) := by ring
    _ ≤ _ := by rw [ht,one_mul]

omit [NormedSpace ℝ P] in
lemma offset_at (i : I) (z : D × P) :
    (V.track B).offset P i z = z + (exp (-B.collar.val i) • V.vector,0) := by
  change z + ((V.track B).jump P i ((V.track B).count i)) = _
  rw [Track.jump,Track.finish]
  rfl

lemma tilt_start :
    ∀ᶠ i in cofinite, ∀ z ∈ (V.track B).strip P i, (V.tilt h B P i).perm z = z := by
  filter_upwards [V.narrow_coordinate (P:=P) h B] with i hi
  intro z hz
  have he := (hi z hz).trans (div_le_div_of_nonneg_right (clip_le _ _) (by norm_num))
  rw [tilt,chart_apply,moveAt,Line.final_zero h he,sub_self,zero_smul,add_zero]

lemma tilt_finish :
    ∀ᶠ i in cofinite, ∀ z ∈ (V.track B).strip P i,
      (V.tilt h B P i).perm ((V.track B).offset P i z) =
        (V.track B).offset P i ((V.scale h P i).perm z) := by
  filter_upwards [V.narrow_coordinate (P:=P) h B] with i hi
  intro z hz
  rw [offset_at,offset_at,tilt,chart_apply,moveAt,Prod.fst_add,map_add,map_smul,V.split,
    smul_eq_mul,mul_one,Line.final_slope h (hi z hz),add_sub_add_right_eq_sub,
    V.scale_apply,sub_mul,one_mul,add_right_comm]

theorem aligned (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Along (V.track B) (V.scale h P) (V.tilt h B P) where
  source := V.scale_motion h P (V.track B).weight
  cost := V.tilt_cost h B P
  adapt := ⟨_,le_rfl,V.tilt_boxes h B P⟩
  initial := V.tilt_start h B
  terminal := V.tilt_finish h B

theorem transportable (P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] :
    Transportable a (V.scale h P) :=
  fun _ B => ⟨_,_,rfl,V.aligned h B P⟩

end HaefligerThurston.ThinArray.Internal.Direction
