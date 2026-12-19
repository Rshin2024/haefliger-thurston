import FourierTowerInterpolation
import ThinPlotPeriodic
/-!
# Rapidity of actual motion and variation plots

All occurrences in a row share a bound, even if one row has many
occurrences. The upper norms are the same estimates used in the
adaptive construction. No interpolation inequality is assumed.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real AffinePlot.Sheets
open scoped Topology ContDiff
variable {ι J I : Type} [Fintype ι] {p : Bootstrap.Parameters}
    {f : Family J p} {V : Row J → Set (Lifts ι)}

structure Motion (f : Family J p) (V : Row J → Set (Lifts ι)) : Prop where
  low : ∀ q, ∀ g ∈ V q, torusGauge g 1 ≤ exp (-(f.T q)/3)
  high : ∀ q, ∀ g ∈ V q, ∀ r, p.r₀≤r → torusGauge g r ≤ f.upper q r

namespace Motion
variable (h : Motion f V)
include h

lemma base {l : ℕ} (need : Need (1/3) (1/10) p.gross l (p.r₀-1))
    (early : ∀ ν, Paid (1/3) (1/10) ((f.X ν).T 0) (p.r₀-1))
    (q : Row J) (g : Lifts ι) (hg : g ∈ V q) :
    ∀ r ≤ l+1, torusGauge g r ≤ exp (-(1/10)*f.T q) := by
  have hp := p.orderLarge
  have e : p.r₀-1+1=p.r₀ := by omega
  apply all_lower (by norm_num) (f.pos q).le need
    ((early q.1).mono (by norm_num) ((f.X q.1).time_mono (Nat.zero_le _)))
  · exact (h.low q g hg).trans_eq (by ring_nf)
  · rw [e]
    exact (h.high _ _ hg _ le_rfl).trans (f.gross_base q)

theorem cofinite_decay (r : ℕ) :
    ∀ᶠ q in cofinite, ∀ g ∈ V q, torusGauge g r ≤ exp (-(1/10)*f.T q) := by
  obtain ⟨m,hm,hn⟩ := ((eventually_ge_atTop p.r₀).and
    (enough_order (by norm_num : (1:ℝ)/10<1/3) p.gross r)).exists
  have hs := Nat.le_succ_of_le hm
  filter_upwards [f.gross_eventually hs,
    f.diverge.eventually (enough_time (by norm_num : (1:ℝ)/10<1/3) m)] with q hq hc
  intro g hg
  apply (Tame.gauge_mono g (Nat.le_succ _)).trans
  apply low_order (by norm_num) (f.pos q).le hn hc
  · exact (h.low q g hg).trans_eq (by ring_nf)
  · exact (h.high _ _ hg _ hs).trans hq

theorem uniform (r : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ q, ∀ g ∈ V q, torusGauge g r ≤ C*exp (-(1/10)*f.T q) := by
  let B := fun q => f.upper q (max r p.r₀) / exp (-(1/10)*f.T q)
  obtain ⟨D,hD⟩ := ((eventually_cofinite.mp (h.cofinite_decay r)).image B).exists_le
  refine ⟨max 1 D,le_max_left _ _,fun q g hg => ?_⟩
  by_cases e : ∀ u ∈ V q, torusGauge u r ≤ exp (-(1/10)*f.T q)
  · exact (e g hg).trans (le_mul_of_one_le_left (exp_pos _).le (le_max_left _ _))
  · apply ((Tame.gauge_mono g (le_max_left _ _)).trans
      (h.high _ _ hg _ (le_max_right _ _))).trans
    exact (div_le_iff₀ (exp_pos _)).mp ((hD _ ⟨q,e,rfl⟩).trans (le_max_right _ _))

theorem rapid {a : ThinArray.Weight I} {w : ThinArray.Witness a} {q : I → Row J}
    (hw : Assembly.Rates.Dominates (f.T ∘ q) w.val) (g : I → Lifts ι)
    (hg : ∀ i, g i ∈ V (q i)) :
    ThinArray.Field w (fun i => displacement (g i)) := by
  refine ⟨fun i => (regular _).smooth,fun r => ?_⟩
  obtain ⟨C,hc,e⟩ := h.uniform r
  let b := fun i => C*exp (-(1/10)*f.T (q i))
  refine ⟨b,?_,fun i => (Tame.size (g i) _).mono le_rfl (e _ _ (hg i))⟩
  intro M hm
  apply Assembly.Rates.eventual (zero_le_one.trans hc)
  filter_upwards [hw (10*M) (by positivity)] with i hi
  change 10*M*w.val i ≤ f.T (q i) at hi
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (zero_le_one.trans hc)

theorem field (g : Row J → Lifts ι) (hg : ∀ q, g q ∈ V q) :
    ThinArray.Field f.witness (fun q => displacement (g q)) :=
  h.rapid (q:=id) f.witness_gap g hg

end Motion
end HaefligerThurston.Fourier.Tower
