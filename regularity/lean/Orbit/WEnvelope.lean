import Orbit.WSeq
import Orbit.WRead
import Orbit.WTarget
import Orbit.WDyad
import Orbit.PFormLaws
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # A common integration ball and a vanishing bound for the Gram error -/
noncomputable section
namespace HTOrbit
open MeasureTheory Metric Filter
open scoped Topology

variable {d : Shape} {n : ℕ} {x : E d} {r δ β a L : ℝ}

theorem uniformD.close_enough {g h : Maps d} (hg : uniformD g) (hh : uniformD h)
    {C : ℕ → ℝ} (hC : Tendsto C atTop atTop) :
    ∀ᶠ m in atTop, ∀ y : E d, dist (g m y) (h m y) ≤ C m := by
  obtain ⟨A, _, ha⟩ := hg
  obtain ⟨B, _, hb⟩ := hh
  filter_upwards [hC.eventually (eventually_ge_atTop (A+B))] with m hm y
  apply (dist_triangle _ y _).trans
  rw [dist_comm y (h m y),dist_eq_norm,dist_eq_norm]
  exact (add_le_add ((ha m).1.size y).value ((hb m).1.size y).value).trans hm

theorem WSeq.read_signal (S : WSeq x r δ β a L) (i : Fin d.p)
    (g : Maps d) (W : ℕ → Weight d) (hg : uniformD g) (hw : Approximable S.N S.G W) :
    signal (fun m => (S.G m).read (S.z m) i (g m) (W m)) := by
  obtain ⟨R,_,hR⟩ := hg.read_support x r
  obtain ⟨B,hB,hbound⟩ := hw.bound
  obtain ⟨_,_,hc⟩ := hg
  refine ⟨fun m => (S.data m).read_continuous (S.valid m) (hc m) (hw.cont m) i,
    max 1 (max R (|a| * B)),le_max_left ..,?_,?_⟩
  · intro m y
    exact ((S.data m).read_bound (S.valid m) i (g m) y (zero_le_one.trans hB)
      (fun k hk => hbound m k hk y)).trans ((le_max_right ..).trans (le_max_right ..))
  · intro m y hy
    exact (S.data m).read_out _ _ _ _ y (hR _ _ (lt_of_le_of_lt
      ((le_max_left ..).trans (le_max_right ..)) hy))

theorem GridData.mean_away {G : Grid d n} (hG : GridData x r β a L G)
    {Ω : Type} [Fintype Ω] (u : Fin n → Ω → Tone d)
    (i j : Fin d.p) (g h : D d) (W V : Weight d)
    (y : E d) (hy : g y ∉ closedBall x r) :
    G.meanGram u i j g h W V y - G.pointTarget i j g h W V y = 0 := by
  have hz (q : Cell d n) : G.bump q (g y) = 0 := by
    by_contra hn
    exact hy (hG.loc q (subset_tsupport _ hn))
  simp [Grid.meanGram, Grid.pointTarget, Grid.pulse, hG.total_out (g y) hy, hz, HTOrbit.W.avg_zero]

namespace WSeq
variable (S : WSeq x r δ β a L)

lemma gram_rate (K K' : ℝ) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ m t, 0 ≤ t →
      a^2 * |K| * |K'| * (S.η m +
        avg (fun k : Fin (S.N m) => bandLoss (S.N m) k.val t) +
        L * (((S.N m:ℝ)+1)/(wh (S.N m))^2)) ≤ ε m := by
  obtain ⟨η,hη,hbound⟩ := bandLoss_bound
  refine ⟨fun m => a^2 * |K| * |K'| * (S.η m + η (S.N m) +
    L * (((S.N m:ℝ)+1)/(wh (S.N m))^2)),?_,?_⟩
  · have ht := ((S.hη.add (hη.comp S.hN)).add
      ((tendsto_succ_div_wh_sq.comp S.hN).const_mul L)).const_mul (a^2 * |K| * |K'|)
    simpa only [Function.comp_def, mul_zero, add_zero] using ht
  · intro m t ht
    exact mul_le_mul_of_nonneg_left
      (add_le_add_left (add_le_add_right ((hbound _).2 t ht) _) _) (by positivity)

end WSeq
end HTOrbit
