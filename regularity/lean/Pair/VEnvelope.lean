import Pair.QAction
import Pair.BKMeas
import Pair.BRawTie
import Mathlib.MeasureTheory.Function.L2Space

/-! # An integrable bound for finite selections of untied labels -/
noncomputable section
namespace HTPair.V
open HTOrbit.V MeasureTheory Filter
open scoped ENNReal Classical

variable {G : Type} [Group G] [Countable G]

/-- The integrals of the first-representative terms have uniformly bounded
finite sums. Almost every point therefore admits one integrable majorant
for all finite choices of pairwise distinct classes. -/
theorem masked_envelope (s : Space G) (v : s.X → G → ℝ)
    (hv : ∀ a, Measurable (fun x => v x a))
    (ht : ∀ᵐ x ∂s.μ, ∀ a b, s.tie x a b → v x a = v x b)
    (gate : s.X → Prop) (hg : MeasurableSet {x | gate x})
    (B : ℝ≥0∞) (hB : B < ∞)
    (hs : ∀ S : Finset G, (∑ a ∈ S, ∫⁻ x, if s.first x a ∧ gate x then
        ENNReal.ofReal ((v x a)^2) else 0 ∂s.μ) ≤ B) :
    ∃ w : s.X → ℝ, Integrable w s.μ ∧
      ∀ᵐ x ∂s.μ, gate x → ∀ S : Finset G, s.ValidFin x S →
        (∑ a ∈ S, (v x a)^2) ≤ w x := by
  let f (a : G) (x : s.X) :=
    if s.first x a ∧ gate x then ENNReal.ofReal ((v x a)^2) else 0
  let W (x : s.X) := ∑' a, f a x
  have hf (a : G) : Measurable (f a) :=
    Measurable.ite ((s.first_meas a).inter hg) ((hv a).pow_const 2).ennreal_ofReal
      measurable_const
  have hm : Measurable W := Measurable.tsum hf
  have hi : (∫⁻ x, W x ∂s.μ) ≤ B := by
    unfold W
    rw [lintegral_tsum (fun a => (hf a).aemeasurable), ENNReal.tsum_eq_iSup_sum]
    exact iSup_le hs
  have hn := (hi.trans_lt hB).ne
  refine ⟨fun x => (W x).toReal, integrable_toReal_of_lintegral_ne_top hm.aemeasurable hn, ?_⟩
  filter_upwards [ht, ae_lt_top' hm.aemeasurable hn] with x hx hw
  intro hgate S hS
  let r (a : G) := (s.rep x a).val
  have hr : Set.InjOn r (↑S : Set G) := by
    intro a ha b hb e
    exact hS a ha b hb ((s.rep_eq x a b).mp (Subtype.ext e))
  apply (ENNReal.ofReal_le_iff_le_toReal hw.ne).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  refine le_trans ?_ (ENNReal.sum_le_tsum (S.image r) (f := fun a => f a x))
  rw [Finset.sum_image hr]
  apply le_of_eq
  refine Finset.sum_congr rfl fun a _ => ?_
  have hfirst : s.first x (r a) := (s.rep x a).property
  unfold f
  rw [ite_eq_left (And.intro hfirst hgate)]
  exact congrArg (fun t => ENNReal.ofReal (t^2)) (hx _ _ (s.rep_tie x a)).symm

end HTPair.V
