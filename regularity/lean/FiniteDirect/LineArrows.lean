import FiniteDirect.Order
import FiniteDirect.LineArcModel
import FiniteDirect.GermSheets

/-! The two orientation classes exhaust the paths of arrows of the
one-dimensional Cʳ germ groupoid. The sliding paths vary the
source along a single fixed local sheet near each parameter. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open Filter Set
open scoped ContDiff Topology

namespace LineArc

lemma slide {f : ℝ → ℝ} {x y : ℝ} (h : ∀ z ∈ uIcc x y, Regular f z) :
    Joined (arrow f x (h x left_mem_uIcc)) (arrow f y (h y right_mem_uIcc)) := by
  let F (z : uIcc x y) := arrow f z.val (h z.val z.property)
  have hc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro z
    let c := chart f z.val (h z.val z.property)
    have hz : coord.symm z.val ∈ c.map.source := (lift_chart (h z.val z.property)).choose_spec.1
    have he : (c.map : L → L) = lift f := (lift_chart (h z.val z.property)).choose_spec.2
    have hs : Continuous (fun t : uIcc x y => coord.symm t.val) :=
      coord.symm.continuous.comp continuous_subtype_val
    apply continuousAt_of_sheet (F := F) c hs.continuousAt
    filter_upwards [(hs.tendsto z).eventually (c.map.open_source.eventually_mem hz)] with t ht
    exact ⟨ht,arrow_eq (h t.val t.property) rfl he.symm.eventuallyEq⟩
  have hp := (convex_uIcc x y).isPathConnected ⟨x,left_mem_uIcc⟩
  exact (hp.joinedIn x left_mem_uIcc y right_mem_uIcc).joined_subtype.map hc

def flip : Chart L where
  map := (Homeomorph.neg L).toOpenPartialHomeomorph
  smooth := contDiffOn_id.neg
  back := contDiffOn_id.neg

def reflection (x : L) := germ flip x (show x ∈ univ from mem_univ x)

lemma reflection_continuous : Continuous reflection :=
  (sheet_continuous flip).comp (continuous_id.subtype_mk (fun x => mem_univ x))

lemma reflection_inverse : inverse (reflection 0) = reflection 0 :=
  germ_eq.mpr ⟨neg_zero,EventuallyEq.rfl⟩

lemma reflection_deriv : (derivative (reflection 0)).val = -1 := by
  change fderiv ℝ (-(id : L → L)) 0 = -1
  rw [fderiv_neg,fderiv_id]
  rfl

lemma ends {f : ℝ → ℝ} {x : ℝ} (hx : Regular f x) :
    Joined (arrow f x hx) (unit 0) ∨ Joined (arrow f x hx) (reflection 0) := by
  obtain ⟨y,z,g,h₁,he,h₂,hg⟩ := splice hx
  have hs : Joined (arrow f x hx) (arrow g z (h₂ z right_mem_uIcc)) := by
    refine (slide h₁).trans ?_
    rw [arrow_same (h₁ y right_mem_uIcc) (h₂ y left_mem_uIcc) he]
    exact slide h₂
  rcases hg with hj|hj
  · left
    apply hs.trans
    have e : arrow g z (h₂ z right_mem_uIcc) = unit (coord.symm z) :=
      arrow_eq _ rfl ((lift_eq hj).trans lift_id.eventuallyEq)
    rw [e]
    exact (PathConnectedSpace.joined _ _).map continuous_unit
  right
  apply hs.trans
  have e : arrow g z (h₂ z right_mem_uIcc) = reflection (coord.symm z) :=
    arrow_eq _ rfl ((lift_eq hj).trans lift_neg.eventuallyEq)
  rw [e]
  exact (PathConnectedSpace.joined _ _).map reflection_continuous

lemma classify (a : Arrow L) : Joined a (unit 0) ∨ Joined a (reflection 0) := by
  obtain ⟨f,x,hx,rfl⟩ := represent a
  have he : arrow (scalar f.map) (coord x) (scalar_regular f x hx) = germ f x hx :=
    arrow_eq _ (coord.symm_apply_apply x) (lift_scalar f.map).eventuallyEq
  rw [← he]
  exact ends _

end LineArc

theorem rank_one_arrows :
    ∃ q : Arrow (Model 1), src q = 0 ∧ tgt q = 0 ∧ inverse q = q ∧
      (derivative q).val = -1 ∧
      ∀ a : Arrow (Model 1), Joined a (unit 0) ∨ Joined a q :=
  ⟨LineArc.reflection 0,rfl,neg_zero,LineArc.reflection_inverse,
    LineArc.reflection_deriv,LineArc.classify⟩

end FiniteOrderTools.FiniteGerms
