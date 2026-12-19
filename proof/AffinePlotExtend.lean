import AffinePlotLifts
import RapidGauge

/-!
# Periodic extension as a group homomorphism

Disjointness of the enlarged balls and invariance of each support
ball make extension commute with products and inverses. The group of
compactly supported inputs is the actual subgroup fixing the outside
of the open radius-1/8 ball.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Sheets
open Rapid Smooth Set Metric
open scoped ContDiff

variable {ι : Type} [Fintype ι] {g h : Diff (Space ι)}

lemma repeat_deck (g : Diff (Space ι)) : Equivariant (repeatMap g) := by
  intro v x
  by_cases hx : Covered x
  · obtain ⟨u,hu⟩ := hx
    have e : dist (v.val+x) (v+u).val < 1/3 := by
      change dist (v.val+x) (v.val+u.val) < _
      rwa [dist_add_left]
    rw [repeat_near _ (v+u) e,repeat_near _ _ hu]
    change v.val+u.val + Rapid.act g (v.val+x-(v.val+u.val)) = _
    rw [add_sub_add_left_eq_sub,add_assoc]
  · have he : ¬Covered (v.val+x) := by
      rintro ⟨u,hu⟩
      apply hx
      refine ⟨u-v,?_⟩
      change dist x (u.val-v.val) < _
      rw [← dist_add_left v.val,add_sub_cancel]
      exact hu
    rw [repeat_off _ he,repeat_off _ hx]

lemma repeat_one : repeatMap (1:Diff (Space ι)) = id := by
  funext x
  by_cases h : Covered x
  · obtain ⟨v,hv⟩ := h
    rw [repeat_near _ _ hv,Rapid.act,one_smul,add_sub_cancel,id_eq]
  · exact repeat_off _ h

lemma repeat_stays (hg : Fixes (supportBall ι) g) {x : Space ι} {u : Deck ι}
    (hx : dist x u.val < 1/3) : dist (repeatMap g x) u.val < 1/3 := by
  have h : Fixes (ball 0 (1/3)) g :=
    fun y hy => hg y (fun e => hy (ball_subset_ball (by norm_num : (1/8:ℝ) ≤ 1/3) e))
  rw [repeat_near _ _ hx,dist_eq_norm,add_sub_cancel_left]
  rw [dist_eq_norm] at hx
  exact mem_ball_zero_iff.mp (h.mapsTo (mem_ball_zero_iff.mpr hx))

lemma repeat_mul (g : Diff (Space ι)) (hh : Fixes (supportBall ι) h) :
    repeatMap (g*h) = repeatMap g ∘ repeatMap h := by
  funext x
  rw [Function.comp_apply]
  by_cases e : Covered x
  · obtain ⟨u,hu⟩ := e
    rw [repeat_near _ _ hu,repeat_near _ _ (repeat_stays hh hu),repeat_near _ _ hu,
      add_sub_cancel_left,acts,Function.comp_apply]
  · rw [repeat_off _ e,repeat_off _ e,repeat_off _ e]

lemma repeat_inverse (hg : Fixes (supportBall ι) g) : repeatMap g⁻¹ ∘ repeatMap g = id := by
  rw [← repeat_mul _ hg,inv_mul_cancel,repeat_one]

def localGroup (ι : Type) [Fintype ι] : Subgroup (Diff (Space ι)) where
  carrier := {u | Fixes (supportBall ι) u}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun a b => Fixes.mul a b
  inv_mem' := fun a => Fixes.inv a

abbrev Pieces (ι : Type) [Fintype ι] := ↥(localGroup ι)

lemma fixes (u : Pieces ι) : Fixes (supportBall ι) u.val := u.property

def repeated (u : Pieces ι) : Equiv.Perm (Space ι) where
  toFun := repeatMap u.val
  invFun := repeatMap u.val⁻¹
  left_inv x := congrFun (repeat_inverse (fixes u)) x
  right_inv x := by
    have e := repeat_inverse (fixes u).inv
    rw [inv_inv] at e
    exact congrFun e x

def extend : Pieces ι →* Lifts ι where
  toFun u := ⟨repeated u,repeat_smooth (fixes u),repeat_smooth (fixes u).inv,repeat_deck _,
    positive_repeat (fixes u) (repeat_inverse (fixes u))⟩
  map_one' := Subtype.ext (Equiv.ext (fun x => congrFun repeat_one x))
  map_mul' u v := Subtype.ext (Equiv.ext (fun x => congrFun (repeat_mul u.val (fixes v)) x))

lemma extend_action (u : Pieces ι) : action (extend u) = repeatMap u.val := rfl

lemma extend_near (u : Pieces ι) {x : Space ι} (hx : ‖x‖ < 1/3) :
    action (extend u) x = Rapid.act u.val x := repeat_zero _ hx

theorem extend_injective (ι : Type) [Fintype ι] :
    Function.Injective (extend (ι:=ι)) := by
  intro u v e
  apply Subtype.ext
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change Rapid.act u.val x = Rapid.act v.val x
  by_cases hx : ‖x‖ < 1/3
  · rw [←extend_near u hx,←extend_near v hx,e]
  · have he : x ∉ supportBall ι := fun he =>
      hx ((mem_ball_zero_iff.mp he).trans (by norm_num))
    rw [fixes u x he,fixes v x he]

end HaefligerThurston.AffinePlot.Sheets
