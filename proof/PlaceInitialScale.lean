import PlaceInitialLinear

/-!
# The initial compression and release maps on all simultaneous simplices

The actual zero-address placement has inverse coordinate formula on
its working strip. The same linear formula extends globally to all
input plots and so gives a map before the chart-domain restriction.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear.Initial
open Rapid ThinArray AffinePlot Set Real Filter Metric
open ThinArray.Internal (moderate_raise moderate_smaller WitnessHalf)
open ThinArray.Internal.Comparison (plot_at)
open Assembly.Rates (Dominates)

variable {I : Type} {a b : Weight I}

structure Scales (a b : Weight I) where
  L : Witness b
  D : I → ℝ
  floor : L.val ≤ D
  cap : D ≤ a.val
  fast : Dominates D L.val

namespace Scales

variable (s : Scales a b)

def total (i : I) := s.L.val i + s.D i

lemma D_nonneg (i : I) : 0 ≤ s.D i := (s.L.nonneg i).trans (s.floor i)

lemma L_le (i : I) : s.L.val i ≤ a.val i := (s.floor i).trans (s.cap i)

lemma total_nonneg (i : I) : 0 ≤ s.total i := add_nonneg (s.L.nonneg i) (s.D_nonneg i)

lemma total_bound (i : I) : s.total i ≤ 2 * a.val i := by
  rw [total,two_mul]
  exact add_le_add (s.L_le _) (s.cap _)

include s in
lemma dominates : Dominates a.val b.val := by
  intro M hm
  filter_upwards [s.L.faster M hm] with i hi
  exact hi.trans (s.L_le i)

lemma total_cost (u : Witness a) : Moderate u.val (fun i => exp |s.total i|) := by
  apply moderate_raise (A:=a.val) _ u.nonneg u.faster.eventually_le
  refine ⟨fun _ => (exp_pos _).le,1,2,zero_le_one,by norm_num,?_⟩
  intro i
  dsimp only
  rw [abs_of_nonneg (s.total_nonneg i),one_mul]
  exact exp_le_exp.mpr (s.total_bound i)

variable {D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {u : Witness a} {n : ℕ}

lemma shrink_cost (u : Witness a) :
    Moderate u.val (fun i => ‖(shrink D P (s.total i)).toContinuousLinearMap‖) :=
  moderate_smaller (s.total_cost u) (fun _ => norm_nonneg _) (fun _ => shrink_norm _)

lemma expand_cost (u : Witness a) :
    Moderate u.val (fun i => ‖(shrink D P (s.total i)).symm.toContinuousLinearMap‖) :=
  moderate_smaller (s.total_cost u) (fun _ => norm_nonneg _) (fun _ => expand_norm _)

lemma restore_over {x : I → Plot (Space D P) n} (h : PlotOver u x) :
    PlotOver s.L (fun i => changed (shrink D P (s.total i)) (x i)) := by
  obtain ⟨R,hr,hR⟩ := h.supports
  have he : ∀ᶠ i in cofinite, s.L.val i ≤ u.val i :=
    u.faster.eventually_le.mono (fun i hi => (s.L_le i).trans hi)
  refine ⟨varying_change _ h.smooth (s.shrink_cost u) (s.expand_cost u) he,R,hr,?_⟩
  intro i t
  apply fixes_linear _ (hR i t)
  intro z hz
  have hh := mem_closedBall_zero_iff.mp (box_ball (u.nonneg i) hr hz)
  rw [Prod.norm_def,Prod.norm_def] at hh
  rw [shrink_apply,box_iff,norm_smul,Real.norm_of_nonneg (exp_pos _).le,Prod.norm_def]
  exact ⟨mul_le_mul (exp_le_exp.mpr (neg_le_neg (le_add_of_nonneg_right (s.D_nonneg i))))
    (max_le (le_of_max_le_left hh) (le_of_max_le_left (le_of_max_le_right hh))) (by positivity) (exp_pos _).le,le_of_max_le_right (le_of_max_le_right hh)⟩

lemma release_over {x : I → Plot ((ℝ × D) × P) n} (h : PlotOver u x) :
    PlotOver (WitnessHalf u) (fun i => changed (shrink D P (s.total i)).symm (x i)) := by
  obtain ⟨R,hr,hR⟩ := h.supports
  have he : ∀ᶠ i in cofinite, (WitnessHalf u).val i ≤ u.val i :=
    Eventually.of_forall (fun i => half_le_self (u.nonneg i))
  have hv := varying_change (fun i => (shrink D P (s.total i)).symm) h.smooth
    (s.expand_cost u) (s.shrink_cost u) he
  apply plot_from_tail (x:=fun i => changed (shrink D P (s.total i)).symm (x i)) hv hr
  filter_upwards [u.faster 4 (by norm_num)] with i hi
  intro t
  apply fixes_linear _ (hR i t)
  intro z hz
  obtain ⟨hx,hy⟩ := box_iff.mp hz
  have he' : exp (s.total i) * ‖z.1‖ ≤ exp (-(WitnessHalf u).val i) * R := by
    apply (mul_le_mul_of_nonneg_left hx (exp_pos _).le).trans
    rw [← mul_assoc,← exp_add]
    apply mul_le_mul_of_nonneg_right (exp_le_exp.mpr _) hr
    change s.total i + -u.val i ≤ -(u.val i/2)
    linarith [s.total_bound i]
  rw [expand_apply,box_iff,Prod.norm_def,norm_mul,norm_smul,
    Real.norm_of_nonneg (exp_pos _).le]
  refine ⟨(mul_le_mul_of_nonneg_left (norm_fst_le _) (exp_pos _).le).trans he',
    max_le ((mul_le_mul_of_nonneg_left (norm_snd_le _) (exp_pos _).le).trans ?_) hy⟩
  exact he'.trans (mul_le_of_le_one_left hr (exp_le_one_iff.mpr
    (neg_nonpos.mpr ((WitnessHalf u).nonneg i))))

end Scales
end HaefligerThurston.Placement.Linear.Initial
