import FiniteCritical.AverageMean
import FiniteCritical.WordRatio

/-!
The right factor in a product is fixed at each choice. The same
precomposition therefore acts on the entire mean. This is an exact
identity of continuous jets before taking any estimate.
-/
noncomputable section

namespace Critical.Average
open FiniteOrderTools.Rapid
open MeasureTheory Set Equiv Metric Spectral
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {r : ℕ} {a b R : ℝ} {f D : Perm E}

theorem regular_list {ι : Type*} {c : ι → Perm E}
    (hc : ∀ i, Small r R a (c i)) (xs : List ι) :
    Regular r (offset ((xs.map c).prod)) := by
  let := FiniteDimensional.proper ℝ E
  have H : ∀ l : List ι, Shift.Supported (closedBall (0:E) R) (l.map c).prod ∧
      ContDiff ℝ r ((l.map c).prod : E → E) := by
    intro l
    induction l with
    | nil => exact ⟨Shift.Supported.one _, contDiff_id⟩
    | cons i t ih =>
      exact ⟨(hc i).supp.mul ih.1, (hc i).regular.comp ih.2⟩
  obtain ⟨hs,hd⟩ := H xs
  exact ⟨hd.sub contDiff_id, HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:E) R) (Function.support_subset_iff'.mpr (offset_off hs))⟩

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

theorem jump (hD : Small r R b D) (hf : Regular r (offset f))
    (h : Regular r (offset (f*D))) :
    jet μ h - jet μ (regular hD) =
      jet μ (hf.pull (homeo hD) hD.regular) := by
  have e : offset (f*D) = (offset f ∘ homeo hD) + offset D := by
    funext x
    change f (D x) - x = (f (D x) - D x) + (D x - x)
    rw [sub_add_sub_cancel]
  exact sub_eq_iff_eq_add.mpr ((jet_congr μ _ ((hf.pull (homeo hD) hD.regular).add
    (regular hD)) e).trans (jet_add μ _ _))

/-- Unconditional control of the size of every possible next increment. -/
theorem jump_bound (hr : 1 ≤ r) (hD : Small r R b D) (hb : b ≤ 1)
    (hdet : Calculus.detCost E * b ≤ 1/2)
    (hf : Small r (1/2) a f) (h : Regular r (offset (f*D))) :
    ‖jet μ h - jet μ (regular hD)‖ ≤
      pullCost E r * (count E r * (volFactor μ * a)) := by
  let := FiniteDimensional.proper ℝ E
  rw [jump μ hD (regular hf)]
  exact (jet_pull μ (regular hf) hr (homeo hD) hD.regular hD.size hb hdet).trans
    (mul_le_mul_of_nonneg_left
      (jet_size μ (regular hf) (isCompact_closedBall _ _) (offset_off hf.supp) hf.size)
      (pullCost_nonneg _ _))

theorem jump_mean {ι : Type*} [Fintype ι] (w : ι → ℝ) (F : ι → Perm E)
    (hr : 1 ≤ r) (hD : Small r R b D) (hb : b ≤ 1) (hdet : Calculus.detCost E * b ≤ 1/2)
    (hf : ∀ i, Regular r (offset (F i))) (h : ∀ i, Regular r (offset (F i * D)))
    (hm : ‖∑ i, w i • jet μ (hf i)‖ ≤ a) :
    ‖∑ i, w i • (jet μ (h i) - jet μ (regular hD))‖ ≤ pullCost E r * a := by
  have hs := Regular.sum Finset.univ (fun i => (hf i).smul (w i))
  have he := jet_pull μ hs hr (homeo hD) hD.regular hD.size hb hdet
  have hopen : jet μ (hs.pull (homeo hD) hD.regular) =
      ∑ i, w i • (jet μ (h i) - jet μ (regular hD)) := by
    have hq (i) := (hf i).pull (homeo hD) hD.regular
    calc
      _ = jet μ (Regular.sum Finset.univ (fun i => (hq i).smul (w i))) := by
        apply jet_congr
        funext x
        rw [Function.comp_apply, Finset.sum_apply, Finset.sum_apply]
        rfl
      _ = ∑ i, w i • jet μ (hq i) := jet_mean μ w hq
      _ = _ := Finset.sum_congr rfl fun i _ => by rw [jump μ hD (hf i) (h i)]
  rw [hopen] at he
  exact he.trans (mul_le_mul_of_nonneg_left ((le_of_eq (congrArg norm (jet_mean μ w hf))).trans hm)
    (pullCost_nonneg _ _))

end Critical.Average
