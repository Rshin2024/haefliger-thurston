import AffinePlotExtend

/-!
# Lossless transfer of the displacement gauges

On each chart the displacement is precisely a translate of the original
one. On the remaining open neighborhoods it is zero. The reverse bound
follows from the chart at the origin.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Sheets
open Rapid Smooth Metric Filter
open scoped ContDiff Topology

variable {ι : Type} [Fintype ι] {x : Space ι} {n : ℕ} {C : ℝ}

lemma translated_local (g : Pieces ι) {v : Deck ι} (hx : dist x v.val < 1/3) :
    displacement (extend g) =ᶠ[𝓝 x] fun y => move g.val (y-v.val) := by
  filter_upwards [repeat_local g.val hx] with y hy
  rw [displacement,extend_action,Pi.sub_apply,id_eq,hy,move,Pi.sub_apply,id_eq]
  abel

lemma periodic_local (g : Pieces ι) (hx : ‖x‖ < 1/3) :
    displacement (extend g) =ᶠ[𝓝 x] move g.val := by
  have e := translated_local g (v:=0) (x:=x) (by simpa using hx)
  simpa using e

lemma periodic_off (g : Pieces ι) (hx : ¬Covered x) :
    displacement (extend g) =ᶠ[𝓝 x] 0 := by
  filter_upwards [repeat_away (fixes g) hx] with y hy
  rw [displacement,extend_action,Pi.sub_apply,hy,sub_self,Pi.zero_apply]

theorem periodic_size (g : Pieces ι) :
    Size (displacement (extend g)) n C ↔ Size (move g.val) n C := by
  constructor
  · intro h x k hk
    by_cases hx : ‖x‖ < 1/3
    · rw [← ((periodic_local g hx).iteratedFDeriv ℝ k).eq_of_nhds]
      exact h x k hk
    · have hs : Fixes (closedBall 0 (1/8)) g.val := fun y hy =>
        fixes g y (fun he => hy (ball_subset_closedBall he))
      have hx' : x ∉ closedBall 0 (1/8) :=
        fun e => hx ((mem_closedBall_zero_iff.mp e).trans_lt (by norm_num))
      exact (hs.off isClosed_closedBall hx' k le_rfl).trans h.nonneg
  · intro h x k hk
    by_cases hx : Covered x
    · obtain ⟨v,hv⟩ := hx
      rw [((translated_local g hv).iteratedFDeriv ℝ k).eq_of_nhds,iteratedFDeriv_comp_sub]
      exact h _ k hk
    · exact (vanished (periodic_off g hx) k k le_rfl).trans h.nonneg

def torusGauge (g : Lifts ι) (n : ℕ) := ⨆ i : Fin (n+1), jet (displacement g) i.val

lemma torusGauge_le {g : Lifts ι} (h : Size (displacement g) n C) :
    torusGauge g n ≤ C :=
  ciSup_le fun i => (h.mono (Nat.le_of_lt_succ i.isLt) le_rfl).jet_le

lemma torusGauge_size {g : Lifts ι} (h : BoundedJets (displacement g)) (n : ℕ) :
    Size (displacement g) n (torusGauge g n) := by
  intro p i hi
  apply (h.le i p).trans
  let k : Fin (n+1) := ⟨i,by omega⟩
  exact le_ciSup (f:=fun j : Fin (n+1) => jet (displacement g) j.val)
    (Set.finite_range _).bddAbove k

theorem extension_gauge (g : Pieces ι) (n : ℕ) :
    torusGauge (extend g) n = Rapid.gauge g.val n := by
  have h : BoundedJets (displacement (extend g)) := by
    intro k
    exact ⟨_,(periodic_size g).mpr (gauge_size _ k)⟩
  exact le_antisymm (torusGauge_le ((periodic_size g).mpr (gauge_size _ _)))
    (gauge_le ((periodic_size g).mp (torusGauge_size h _)))

theorem extension_ratio (g h : Pieces ι) (n : ℕ) :
    torusGauge (extend g * (extend h)⁻¹) n = Rapid.gauge (g.val * h.val⁻¹) n := by
  rw [← map_inv,← map_mul,extension_gauge]
  rfl

end HaefligerThurston.AffinePlot.Sheets
