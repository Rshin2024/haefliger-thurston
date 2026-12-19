import ThinScaleProfile

/-!
# Positive slope families and the two shrinking factors

Any moderate positive slope is the ratio of two shrinking factors.
For one of these factors the chart is the identity. The ratio is
used to construct one spatial chart with the required endpoint slope.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid Real Set Filter

variable {I : Type} {A B c d : I → ℝ} {a b : Weight I}

lemma moderate_smaller (h : Moderate A c) (hd : ∀ i, 0 ≤ d i) (e : d ≤ c) : Moderate A d := by
  obtain ⟨_,r,s,hr,hs,hc⟩ := h
  exact ⟨hd,r,s,hr,hs,fun i => (e i).trans (hc i)⟩

lemma moderate_abs (h : Moderate A c) : Moderate A (fun i => |c i|) := by
  simpa only [abs_of_nonneg (h.1 _)] using h

lemma moderate_exp (h : Moderate A c) (ha : Assembly.Rates.Proper A)
    (e : Assembly.Rates.Dominates B A) : ∀ᶠ i in cofinite, c i ≤ exp (B i) := by
  have hf : Assembly.Rates.Rapid A (fun i => exp (-B i)) :=
    e.rapid zero_le_one (fun _ => (one_mul _).symm.le)
  have he := h.cost hf (fun i => (exp_pos _).le)
  filter_upwards [he.eventually_small ha] with i hi
  change c i * exp (-B i) < 1 at hi
  rw [exp_neg,← div_eq_mul_inv,div_lt_one (exp_pos _)] at hi
  exact hi.le

def WitnessHalf (w : Witness a) : Witness a where
  val i := w.val i / 2
  nonneg i := div_nonneg (w.nonneg i) (by norm_num)
  faster M hm := by
    filter_upwards [w.faster (2*M) (by positivity)] with i hi
    linarith

structure Positive (a : Weight I) (d : I → ℝ) : Prop where
  pos : ∀ i, 0 < d i
  direct : Moderate a.val d
  inverse : Moderate a.val d⁻¹

namespace Positive

lemma raise (h : Positive a d) (e : ∀ᶠ i in cofinite, a.val i ≤ b.val i) : Positive b d :=
  ⟨h.pos,moderate_raise h.direct (fun i => (b.positive i).le) e,
    moderate_raise h.inverse (fun i => (b.positive i).le) e⟩

lemma inv (h : Positive a d) : Positive a d⁻¹ :=
  ⟨fun i => inv_pos.mpr (h.pos i),h.inverse,by rw [inv_inv];exact h.direct⟩

def clip (d : I → ℝ) (i : I) := min (d i) 1

lemma clip_le (d : I → ℝ) (i : I) : clip d i ≤ 1 := min_le_right ..

lemma clipped (h : Positive a d) : Positive a (clip d) := by
  have hp (i) : 0 < clip d i := lt_min (h.pos i) zero_lt_one
  refine ⟨hp,moderate_smaller (Moderate.one _) (fun i => (hp i).le) (clip_le d),
    moderate_smaller (h.inverse.add_one (fun i => (a.positive i).le))
      (fun i => (inv_pos.mpr (hp i)).le) ?_⟩
  intro i
  change (min (d i) 1)⁻¹ ≤ (d i)⁻¹ + 1
  rcases le_total (d i) 1 with hi|hi
  · rw [min_eq_left hi]
    exact le_add_of_nonneg_right zero_le_one
  · rw [min_eq_right hi,inv_one]
    exact le_add_of_nonneg_left (inv_pos.mpr (h.pos i)).le

lemma ratio (h : Positive a d) (i : I) : clip d i / clip d⁻¹ i = d i := by
  have hp := h.pos i
  simp only [clip,Pi.inv_apply]
  rcases le_total (d i) 1 with hi|hi
  · rw [min_eq_left hi,min_eq_right ((one_le_inv₀ hp).mpr hi),div_one]
  · rw [min_eq_right hi,min_eq_left ((inv_le_one₀ hp).mpr hi),div_inv_eq_mul,one_mul]

end Positive

namespace Line

lemma chart_jets (h : Positive a d) (he : ∀ i, d i ≤ 1) :
    Jets a.val (fun _ => univ) (fun i => ⇑(chart (h.pos i) (he i)).perm) := by
  have hj : Jets a.val (fun _ => univ) (fun _ => core) := by
    refine ⟨fun _ => core_smooth,?_⟩
    intro n
    obtain ⟨C,hC,hk⟩ := compact_size core_smooth core_compact (n+1)
    exact ⟨_,Moderate.const _ hC,fun _ x _ k hk' => hk x _ (Nat.succ_le_succ hk')⟩
  have hm : Moderate a.val (fun i => |d i - 1|) :=
    moderate_smaller (Moderate.one _) (fun _ => abs_nonneg _) (fun i =>
      abs_le.mpr ⟨by change -1 ≤ d i - 1;linarith [h.pos i],by change d i - 1 ≤ 1;linarith [he i]⟩)
  exact (Jets.identity _ _).add (hj.scale (r:=fun i => d i-1) hm) (fun i => (a.positive i).le)

lemma inverse_chart_jets (h : Positive a d) (he : ∀ i, d i ≤ 1) :
    Jets a.val (fun _ => univ) (fun i => ⇑(chart (h.pos i) (he i)).perm.symm) :=
  inverse_jets (F:=fun i => chart (h.pos i) (he i)) (fun i => (a.positive i).le)
    (chart_jets h he) h.inverse (fun i => inverse_slope _ (h.pos i) (slope (he i)))

end Line

end HaefligerThurston.ThinArray.Internal
