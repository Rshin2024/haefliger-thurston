import PrefixFourier
import RapidCompact

/-!
# Disjoint lattice copies of the initial Euclidean support

The initial maps fix the complement of the radius-1/8 ball. Periodize
on the larger radius-1/3 balls. These charts are disjoint, and every
point not covered by them has a neighborhood on which the resulting
map is the identity.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Sheets
open Rapid Smooth Prefix.Phase Set Metric Filter
open scoped Topology ContDiff

variable {ι : Type} [Fintype ι]

abbrev Deck (ι : Type) [Fintype ι] := Lattice (standard ι)
def supportBall (ι : Type) [Fintype ι] := ball (0:Space ι) (1/8)

lemma integer_coord (v : Deck ι) (i : ι) : ∃ k : ℤ, (k:ℝ) = v.val i := by
  obtain ⟨k,hk⟩ := ((standard ι).mem_span_iff_repr_mem ℤ _).mp v.property i
  exact ⟨k,by simpa [standard] using hk⟩

lemma short_lattice (v : Deck ι) (h : ‖v.val‖ < 1) : v = 0 := by
  apply Subtype.ext
  ext i
  obtain ⟨k,hk⟩ := integer_coord v i
  have e : |(k:ℝ)| < 1 := by
    rw [hk,← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ _).trans_lt h
  have e' : |k| < 1 := by exact_mod_cast e
  have hz : k = 0 := by have := abs_lt.mp e'; omega
  change v.val i = 0
  rw [← hk,hz,Int.cast_zero]

lemma unique_sheet {x : Space ι} {u v : Deck ι}
    (hu : dist x u.val < 1/3) (hv : dist x v.val < 1/3) : u = v := by
  apply sub_eq_zero.mp
  apply short_lattice
  change ‖u.val - v.val‖ < 1
  rw [← dist_eq_norm]
  rw [dist_comm] at hu
  linarith [dist_triangle u.val x v.val]

def Covered (x : Space ι) := ∃ v : Deck ι, dist x v.val < 1/3

def repeatMap (g : Diff (Space ι)) (x : Space ι) : Space ι := by
  classical
  exact if h : Covered x then h.choose.val + Rapid.act g (x-h.choose.val) else x

variable {x : Space ι} {g h : Diff (Space ι)}

lemma repeat_near (g : Diff (Space ι)) (v : Deck ι) (hx : dist x v.val < 1/3) :
    repeatMap g x = v.val + Rapid.act g (x-v.val) := by
  classical
  have he : Covered x := ⟨v,hx⟩
  rw [repeatMap,dite_eq_left he,unique_sheet he.choose_spec hx]

lemma repeat_zero (g : Diff (Space ι)) (hx : ‖x‖ < 1/3) : repeatMap g x = Rapid.act g x := by
  rw [repeat_near g (0:Deck ι) (by simpa using hx)]
  simp

lemma repeat_off (g : Diff (Space ι)) (hx : ¬Covered x) : repeatMap g x = x := by
  classical
  rw [repeatMap,dite_eq_right hx]

lemma repeat_local (g : Diff (Space ι)) {v : Deck ι} (hx : dist x v.val < 1/3) :
    repeatMap g =ᶠ[𝓝 x] fun y => v.val + Rapid.act g (y-v.val) := by
  filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hx)] with y hy
  exact repeat_near g v hy

lemma repeat_away (hg : Fixes (supportBall ι) g) (hx : ¬Covered x) :
    repeatMap g =ᶠ[𝓝 x] id := by
  filter_upwards [ball_mem_nhds x (by norm_num : (0:ℝ)<1/8)] with y hy
  by_cases h : Covered y
  · obtain ⟨v,hv⟩ := h
    have he : y - v.val ∉ supportBall ι := by
      intro h
      have e := mem_ball_zero_iff.mp h
      rw [← dist_eq_norm] at e
      have hy' : dist x y < 1/8 := by rw [dist_comm]; exact hy
      exact hx ⟨v,by linarith [dist_triangle x y v.val]⟩
    rw [repeat_near g v hv,hg _ he,add_sub_cancel,id_eq]
  · exact repeat_off g h

theorem repeat_smooth (hg : Fixes (supportBall ι) g) : ContDiff ℝ ∞ (repeatMap g) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : Covered x
  · obtain ⟨v,hv⟩ := h
    apply ContDiffAt.congr_of_eventuallyEq _ (repeat_local _ hv)
    exact contDiffAt_const.add ((smooth g).contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const))
  · exact contDiffAt_id.congr_of_eventuallyEq (repeat_away hg h)

end HaefligerThurston.AffinePlot.Sheets
