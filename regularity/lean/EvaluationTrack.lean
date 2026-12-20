import EvaluationPrimitive
/-!
# The rescaled trajectory as an exact solution of the path equation
-/
noncomputable section
namespace HaefligerThurston.Evaluation.Global.System
open HaefligerThurston.Evaluation.Path Set Metric Filter intervalIntegral
open scoped Topology ContDiff NNReal
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E} (G : System F)


lemma map_cont (x : E) : Continuous (fun s => G.map s x) :=
  continuous_iff_continuousAt.mpr fun t => (G.velocity t x).continuousAt

def track (p : ℝ × E) : Paths E :=
  ⟨fun u => G.map (u.val * p.1) p.2,(G.map_cont _).comp (by fun_prop)⟩

lemma track_zero (x : E) : G.track (0,x) = constant E x := by
  apply ContinuousMap.ext; intro s
  change G.map (s.val*0) x = x
  rw [mul_zero,G.initial]

lemma track_end (p : ℝ × E) : G.track p endpoint = G.map p.1 p.2 := by
  change G.map (1*p.1) p.2 = _
  rw [one_mul]

lemma rescale (p : ℝ × E) (u : ℝ) :
    HasDerivAt (fun s => G.map (s*p.1) p.2) (p.1 • F (G.map (u*p.1) p.2)) u := by
  have h := (G.velocity (u*p.1) p.2).scomp (h:=fun s => s*p.1) u ((hasDerivAt_id' u).mul_const p.1)
  rw [one_mul] at h
  exact h

lemma track_bound {L : ℝ≥0} (hl : ∀ y, ‖F y‖ ≤ L) (p : ℝ × E) (x : E) :
    ‖G.track p - G.track (0,x)‖ ≤ |p.1| * L + ‖p.2-x‖ := by
  rw [track_zero,ContinuousMap.norm_le _ (by positivity)]
  intro u
  change ‖G.map (u.val*p.1) p.2 - x‖ ≤ _
  have h := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (G.rescale p s).hasDerivWithinAt)
    (C:=|p.1| * L)
    (fun s _ => by rw [norm_smul, Real.norm_eq_abs];exact
      mul_le_mul_of_nonneg_left (hl _) (abs_nonneg _))
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩) u.property
  rw [zero_mul,G.initial,Real.norm_eq_abs,sub_zero,abs_of_nonneg u.property.1] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ p.2 _).trans (add_le_add
    (h.trans (mul_le_of_le_one_right (by positivity) u.property.2)) le_rfl)

lemma track_cont_zero {L : ℝ≥0} (hl : ∀ y, ‖F y‖ ≤ L) (x : E) : ContinuousAt G.track (0,x) := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  have h : ContinuousAt (fun p : ℝ × E => |p.1| * L + ‖p.2-x‖) (0,x) := by fun_prop
  obtain ⟨δ,hδ,q⟩ := Metric.continuousAt_iff.mp h ε hε
  refine ⟨δ,hδ,fun {p} hp => ?_⟩
  have he := q hp
  simp only [abs_zero,zero_mul,sub_self,norm_zero,add_zero,dist_zero_right,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ |p.1| * (L:ℝ) + ‖p.2-x‖ by positivity)] at he
  rw [dist_eq_norm]
  exact (G.track_bound hl p x).trans_lt he

variable [CompleteSpace E]
lemma track_integral (hf : Continuous F) (p : ℝ × E) (s : Interval) :
    p.1 • (∫ v in (0:ℝ)..s.val, F (extend (G.track p) v)) =
      G.track p s - p.2 := by
  have hcont : Continuous (fun v : ℝ => p.1 • F (G.map (v*p.1) p.2)) :=
    continuous_const.smul (hf.comp ((G.map_cont p.2).comp (by fun_prop)))
  have h := integral_eq_sub_of_hasDerivAt (a:=0) (b:=s.val)
    (fun u _ => G.rescale p u) (hcont.intervalIntegrable _ _)
  rw [zero_mul,G.initial] at h
  rw [← integral_smul]
  apply Eq.trans _ h
  apply integral_congr
  intro v hv
  rw [uIcc_of_le s.property.1] at hv
  change p.1 • F (Path.extend (G.track p) v) = p.1 • F (G.map (v*p.1) p.2)
  rw [Path.extend,projIcc_of_mem zero_le_one (show v ∈ Icc (0:ℝ) 1 from
    ⟨hv.1,hv.2.trans s.property.2⟩)]
  rfl

end HaefligerThurston.Evaluation.Global.System
