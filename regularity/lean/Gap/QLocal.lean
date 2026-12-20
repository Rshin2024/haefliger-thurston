import FiniteCritical.HalfStep
import FiniteCritical.LaunchSobolev
import FiniteCritical.AverageDescent
import FiniteCritical.Extend

/-! # Compactly supported local perfectness from finite averages

Both the integral descent and the expansion of sparse sets use the
actual smooth motions furnished by the coordinate calculation.
-/
noncomputable section
namespace Gap
open Critical Critical.Spectral MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {r : ℕ}

def Averages (μ : Measure E) [μ.IsAddHaarMeasure] (r : ℕ) : Prop :=
  ∀ b : ℝ, 0 < b → b ≤ 1/32 →
    ∃ (p : Distribution (E ≃ₜ E)) (hg : ∀ i, Good r b (p.actor i))
      (R K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ),
        LocalAverage μ p hg R K ∧ ‖R‖ ≤ b ∧ HasFiniteRank K

theorem expansion (avg : Averages μ r) : Expansion μ r := by
  intro L hL
  obtain ⟨b,h₀,_,hb,ht,hj⟩ := expansion_budget E (by norm_num : (0:ℝ)<1/32) hL
  obtain ⟨p,hg,R,K,he,hr,hk⟩ := avg b h₀ hb
  obtain ⟨v,hv,hex⟩ := he.expands hk hr h₀ (by linarith) (by linarith) ht (fun i => hj (hg i))
  let e := (Fintype.equivFin p.ι).symm
  let g (i : Fin (Fintype.card p.ι)) := (p.actor (e i)).toEquiv
  refine ⟨Fintype.card p.ι, Fintype.card_pos, g,
    ordered_actors hb (fun i => p.actor (e i)) (fun i => hg (e i)),v,hv,?_⟩
  intro S _ hS hμ
  have eq : (⋃ i, g i '' S) = ⋃ i, p.actor i '' S := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨e i,hi⟩
    · rintro ⟨i,hi⟩
      obtain ⟨j,rfl⟩ := e.surjective i
      exact ⟨j,hi⟩
  rw [eq]
  exact hex S hS hμ

theorem fixed (I : Type) [Fintype I] [Nonempty I] (hr : 1 ≤ r)
    (hav : Averages (volume : Measure (EuclideanSpace ℝ I)) r) :
    FixedLocal (EuclideanSpace ℝ I) r := by
  apply fixed_after_analysis hr _ (Extend.prepared volume hr) (expansion hav)
  apply Launch.Full.ready
  apply Launch.of_jet I hr
  intro D hD
  refine ⟨Average.finalCost r D, Average.finalCost_ge r hD, ?_⟩
  intro δ hδ
  obtain ⟨η,c,F,m,hη,hc,hF,h⟩ := Average.descent_of_average hav hr hD hδ
  exact ⟨η,c,Average.ratioCost r D,F,2*m,hη,hc,Average.ratioCost_ge r hD,hF,h⟩

#print axioms fixed

end Gap
