import SlitSlack
import ThinArrayLattice

/-!
# Bounded support conditions in physical coordinates

The solid region intersects each passive predicate with an ordinary
common ball. Its normal mark admits cutoffs and distributes over
products of other such support groups.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Set Filter Metric Real

variable {I E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {a : Weight I}

structure Shape (I E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  data : Profile I E
  ok : data.Admissible

namespace Shape

variable (U V : Shape I E)

def solid (a : Weight I) : Region a E where
  zone w R i := closedBall 0 R ∩ U.data.allows i (w.val i) R
  grow := fun {_ _} e {_ _} hr hs i =>
    inter_subset_inter (closedBall_subset_closedBall hs) (U.data.grow (e i) hr hs)
  slack w R hr := by
    obtain ⟨S,hs,hS⟩ := U.ok.slack a w R hr
    refine ⟨max (R+1) S,hs.trans (le_max_right ..),?_⟩
    filter_upwards [hS] with i hi
    intro z hz y hy
    refine ⟨mem_closedBall_zero_iff.mpr (le_trans ?_ (le_max_left ..)),
      U.data.grow le_rfl hs (le_max_right ..) (hi z hz.2 y hy)⟩
    rw [dist_eq_norm] at hy
    linarith [norm_le_norm_sub_add y z,mem_closedBall_zero_iff.mp hz.1,
      exp_le_one_iff.mpr (neg_nonpos.mpr (w.nonneg i))]

abbrev mark (a : Weight I) := (U.solid a).mark

def meet : Shape I E := ⟨U.data.intersect V.data,U.ok.intersect V.ok⟩

lemma meet_region (a : Weight I) : (U.meet V).solid a = (U.solid a).inter (V.solid a) := by
  have e (w : Witness a) (R : ℝ) (i : I) : ((U.meet V).solid a).zone w R i =
      ((U.solid a).inter (V.solid a)).zone w R i := by
    ext x
    exact (show (x ∈ closedBall 0 R ∧ x ∈ U.data.allows i (w.val i) R ∩
        V.data.allows i (w.val i) R) ↔ (x ∈ closedBall 0 R ∧ x ∈ U.data.allows i (w.val i) R) ∧
          (x ∈ closedBall 0 R ∧ x ∈ V.data.allows i (w.val i) R) from
      ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2.2⟩⟩)
  have hh : ((U.meet V).solid a).zone = ((U.solid a).inter (V.solid a)).zone :=
    funext fun w => funext fun R => funext fun i => e w R i
  exact (show ∀ X Y : Region a E, X.zone = Y.zone → X = Y by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
    cases h
    rfl) _ _ hh

lemma mark_meet (a : Weight I) : (U.meet V).mark a = U.mark a ⊓ V.mark a := by
  rw [mark,meet_region,Region.mark_inter]

def pull (B : Test I P E) : Shape I P := ⟨_,U.ok.pull B⟩

variable [FiniteDimensional ℝ E]

theorem cuttable (a : Weight I) : (U.solid a).Cuttable := by
  intro w R hr
  obtain ⟨S,c,hs,hc,hS⟩ := U.ok.cutoff a w R hr
  let χ : ContDiffBump (0:E) := ⟨R+1,R+2,by positivity,by linarith⟩
  have hχ : CostField w (fun _ => ⇑χ) :=
    CostField.linear χ.contDiff χ.hasCompactSupport (fun _ => ContinuousLinearMap.id ℝ E)
      (Moderate.const _ (norm_nonneg _))
  let T := max (R+2) S
  refine ⟨T,_,hs.trans (le_max_right ..),hχ.mul hc,?_⟩
  filter_upwards [hS] with i hi
  refine ⟨?_,?_,T,fun _ h => mem_closedBall_zero_iff.mp h.1⟩
  · intro x hx
    have he : x ∈ closedBall (0:E) χ.rIn :=
      closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one) hx.1
    rw [Pi.mul_apply,χ.one_of_mem_closedBall he,hi.1 _ hx.2,one_mul]
  intro x hx
  rw [Pi.mul_apply]
  by_cases he : x ∈ closedBall (0:E) T
  · rw [hi.2 x (fun q => hx ⟨he,U.data.grow le_rfl hs (le_max_right ..) q⟩),mul_zero]
  have hh : χ.rOut ≤ dist x 0 := (le_max_left (R+2) S).trans
    (lt_of_not_ge (mt mem_closedBall.mpr he)).le
  rw [χ.zero_of_le_dist hh,zero_mul]

def ball (I E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Shape I E :=
  let B : Test I E E := ⟨fun _ => ContinuousLinearMap.id ℝ E,1,zero_lt_one,
    fun _ => ContinuousLinearMap.norm_id_le⟩
  ⟨Profile.core I E,B.strips_admissible⟩

lemma ball_le (a : Weight I) : (ball I E).mark a ≤ U.mark a := by
  intro x hx
  obtain ⟨w,y,hy,⟨R,hr,hR⟩,rfl⟩ := Region.out hx
  obtain ⟨S,hs,hS⟩ := U.data.central _ w R hr
  apply (Region.mem hy).mpr
  refine ⟨w,max R S,hr.trans (le_max_left ..),?_⟩
  filter_upwards [hR,hS] with i hi hj
  exact fun z hz => hi z (fun e => hz ⟨closedBall_subset_closedBall (le_max_left ..) e.1,
    U.data.grow le_rfl hs (le_max_right ..) (hj e.2)⟩)

end Shape
end HaefligerThurston.ThinArray.Slit
