import ThinPlotBundle

/-!
# Global compact realization of a vertical perturbation

A compactly supported vertical field with uniform rapid estimates
gives genuine compact diffeomorphisms of the product off a finite
set. The remaining entries can be chosen to be identities.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter AffinePlot Set Metric
open scoped ContDiff

variable {I T E : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Weight I} {w : Witness a} {u : I → T × E → E}

theorem Field.bundle (h : Field w u) {U : I → Set (T × E)} {R : ℝ}
    (hb : ∀ i, U i ⊆ closedBall 0 R)
    (hs : ∀ᶠ i in cofinite, ∀ z ∉ U i, u i z = 0) :
    ∃ G : I → Diff (T × E), Both w.val G ∧ (∀ i, Vertical (G i) ∧ Fixes (U i) (G i)) ∧
      ∀ᶠ i in cofinite, ∀ (t : T) (z : E), G i • (t,z) = (t,z + u i (t,z)) := by
  let v := fun i => (ContinuousLinearMap.inr ℝ T E) ∘ u i
  have hv : Field w v := h.post _
  have hc : BoundedField v := by
    filter_upwards [hs] with i hi
    refine ⟨R,?_⟩
    intro z hz
    have ho : z ∉ U i := fun e => hz.not_ge (mem_closedBall_zero_iff.mp (hb i e))
    exact (congrArg (ContinuousLinearMap.inr ℝ T E) (hi z ho)).trans (map_zero _)
  obtain ⟨y,hy,he⟩ := hv.realize hc
  let good := fun i => (∀ z ∉ U i, u i z = 0) ∧ (∀ z, y i z = z + v i z)
  have hg : ∀ᶠ i in cofinite, good i := hs.and he
  have sel (i : I) : ∃ g : Diff (T × E), Vertical g ∧ Fixes (U i) g ∧ (good i → g.val = y i) := by
    by_cases hi : good i
    · have fix (z) (hz : z ∉ U i) : y i z = z := by
        rw [hi.2]
        change z + ContinuousLinearMap.inr ℝ T E (u i z) = z
        rw [hi.1 _ hz,map_zero,add_zero]
      have e : Inside (y i) R := fun z hz => fix z
        (fun h => hz.not_ge (mem_closedBall_zero_iff.mp (hb i h)))
      let g : Diff (T × E) := ⟨y i,hy.smooth i,hy.inv.smooth i,R,e⟩
      refine ⟨g,?_,fix,fun _ => rfl⟩
      intro z
      change (y i z).1 = _
      rw [hi.2]
      exact add_zero _
    · exact ⟨1,fun _ => rfl,fun _ _ => rfl,fun e => (hi e).elim⟩
  choose G hG using sel
  have eq : ∀ᶠ i in cofinite, move (G i) = v i := by
    filter_upwards [hg] with i hi
    funext z
    change (G i).val z - z = _
    rw [(hG i).2.2 hi,hi.2,add_sub_cancel_left]
  have hd : Decays w.val G := by
    apply decays_of_eventual
    intro n
    obtain ⟨b,hr,hb⟩ := hv.norm n
    exact ⟨b,hr,eq.mono (fun i hi => hi.symm ▸ hb i)⟩
  refine ⟨G,hd.both w.diverge,fun i => ⟨(hG i).1,(hG i).2.1⟩,?_⟩
  filter_upwards [hg] with i hi
  intro t z
  change (G i).val _ = _
  rw [(hG i).2.2 hi,hi.2]
  exact Prod.ext (add_zero _) rfl

end HaefligerThurston.ThinArray
