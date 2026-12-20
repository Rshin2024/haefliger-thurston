import PathsOfferWord

/-! Rebase any jointly controlled actor at the last parameter vertex
for the physical chart. The original analytic bound is used twice. -/

noncomputable section
namespace HaefligerThurston.Paths.Offer
open Fourier Fourier.Graph Fourier.Tower Smooth Localize
open AffinePlot AffinePlot.Sheets
open scoped Classical Diagram ContDiff RealInnerProductSpace

variable {ι : Type} [Fintype ι] {m : ℕ} {R : Gauge.Rates}
  {S : Set (Space ι)} {F : Model ι (Fin (m+1))} {d : ℝ} {g : Point m → Lifts ι}

def twice (R : Gauge.Rates) : Gauge.Rates :=
  { R with joint := fun n r => R.joint n r + R.joint n r
           ja := fun _ _ => add_nonneg (R.ja _ _) (R.ja _ _) }

set_option maxHeartbeats 700000 in
lemma repeatAt (a : Actual S R d F g) (q : Point m) :
    Gauge.Varies d ((twice R).joint m) g (g q) := by
  obtain ⟨U,h,e,u⟩ := a.varies
  let p : Gauge.Total ι m := (q.val,0)
  let V := fun z => U (p+z)
  have v : ContDiff ℝ ∞ V := h.comp (contDiff_const.add contDiff_id)
  have b (n : ℕ) : Rapid.Size V n (d * R.joint m n) := by
    intro x r hr
    unfold V
    rw [iteratedFDeriv_comp_add_left]
    exact e n _ _ hr
  let f := ContinuousLinearMap.inr ℝ (Param m) (Space ι)
  let k := ContinuousLinearMap.snd ℝ (Param m) (Space ι)
  let W := (V ∘ f) ∘ k
  have w : ContDiff ℝ ∞ W := (v.comp f.contDiff).comp k.contDiff
  have x (n : ℕ) : Rapid.Size W n (d*R.joint m n) :=
    Gauge.pre (ContinuousLinearMap.norm_snd_le ..) (v.comp f.contDiff)
      (Gauge.pre (ContinuousLinearMap.norm_inr_le_one ..) v (b n))
  refine ⟨U-W,h.sub w,?_,?_⟩
  · intro n z i hi
    rw [iteratedFDeriv_sub_apply (h.of_le (by simp)).contDiffAt
      (w.of_le (by simp)).contDiffAt]
    change ‖iteratedFDeriv ℝ i U z - iteratedFDeriv ℝ i W z‖ ≤
      d*(R.joint m n+R.joint m n)
    rw [mul_add]
    exact (norm_sub_le _ _).trans (add_le_add (e n _ _ hi) (x n _ _ hi))
  intro t y
  have eq : W (t.val,y)=U (q.val,y) := by
    change U ((q.val,(0:Space ι))+((0:Param m),y))=_
    rw [Prod.mk_add_mk,add_zero,zero_add]
  rw [Pi.sub_apply,eq,u,u]
  simp only [Pi.sub_apply,sub_sub_sub_cancel_right]

lemma last_valid (a : Actual S R d F g) :
    FiniteSlot.Valid (fun q => (g q*(g (AffinePlot.last m))⁻¹).val) :=
  a.valid.mul (a.valid.inv.atTime _)

lemma based [DecidableEq ι] (a : Actual S R d F g) (b : R.small≤1/8) :
    Fourier.Slot.small d (Gauge.normCost ι (twice R) m)
      (fun q => (g q*(g (AffinePlot.last m))⁻¹).val) := by
  have e := a.bounded (AffinePlot.last m)
  have h : Gauge.Actor S (twice R) (g (AffinePlot.last m)) := ⟨e.small,e.high,e.symmetry⟩
  exact (repeatAt a (AffinePlot.last m)).normalized h b

end HaefligerThurston.Paths.Offer
