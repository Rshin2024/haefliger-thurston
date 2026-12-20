import HigherRealTorusRestrict

/-! Local bracket preservation. We use the differential ideal of all
coefficients vanishing on the open chart and equality on the other
copies by periodicity. -/

noncomputable section
namespace HaefligerThurston.TorusJets
open Smooth Prefix.Phase MvPolynomial Metric Filter
open scoped Topology

variable {ι J : Type} [Fintype ι] [DecidableEq ι] {b : Frame ι} {c : Space ι} {r : ℝ}
  {X Y Z W : ι → A ι J} {I : Ideal (Fun ι)}

def away (c : Space ι) (r : ℝ) : Ideal (Fun ι) where
  carrier := {f | ∀ x, dist x c < r → f.val x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro f g hf hg z hz
    change f.val z + g.val z = 0
    rw [hf _ hz,hg _ hz,add_zero]
  smul_mem' := by
    intro a f hf z hz
    change a.val z * f.val z = 0
    rw [hf _ hz,mul_zero]

lemma away_stable (c : Space ι) (r : ℝ) : Jets.Stable (Smooth.chart ι) (away c r) := by
  intro i f hf x hx
  have he : f.val =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball.mpr hx)] with y hy
    exact hf _ (mem_ball.mp hy)
  change fderiv ℝ f.val x (unit i) = 0
  rw [he.fderiv_eq,fderiv_fun_const];rfl

lemma site_mixed (stable : Jets.Stable (Smooth.chart ι) I)
    (X : ι → A ι J) (hy : Y ∈ site I J) : vfBracket (D ι J) X Y ∈ site I J :=
  (Jets.field_region (Jets.lift_stable stable J)).mixed X Y hy

lemma site_left (stable : Jets.Stable (Smooth.chart ι) I)
    (hx : X ∈ site I J) (Y : ι → A ι J) : vfBracket (D ι J) X Y ∈ site I J := by
  rw [Sharp.anti]
  exact Submodule.neg_mem _ (site_mixed stable Y hx)

lemma bracket_congr (stable : Jets.Stable (Smooth.chart ι) I)
    (hx : X-Z ∈ site I J) (hy : Y-W ∈ site I J) :
    vfBracket (D ι J) X Y - vfBracket (D ι J) Z W ∈ site I J := by
  have he : vfBracket (D ι J) X Y - vfBracket (D ι J) Z W =
      vfBracket (D ι J) (X-Z) Y + vfBracket (D ι J) Z (Y-W) := by
    have e := vf_lin_left (D ι J) (X-Z) Z Y
    have e' := vf_lin_right (D ι J) Z (Y-W) W
    rw [sub_add_cancel] at e e'
    rw [e,e'];abel
  rw [he]
  exact Submodule.add_mem _ (site_left stable hx Y) (site_mixed stable Z hy)

lemma disjoint {S T : Set (Flat b)} (h : Disjoint S T)
    (hx : X ∈ site (support b S) J) (hy : Y ∈ site (support b T) J) :
    vfBracket (D ι J) X Y = 0 := by
  have hs := (site_iff _ _).mp (site_left (support_stable S) hx Y)
  have ht := (site_iff _ _).mp (site_mixed (support_stable T) X hy)
  funext i;apply MvPolynomial.ext;intro m
  rw [Pi.zero_apply,coeff_zero]
  apply Subtype.ext;funext x
  by_cases e : π b x ∈ S
  · exact off (ht i m) (Set.disjoint_left.mp h e)
  · exact off (hs i m) e

variable (hr : 0 < r) (h : r < rad b)

omit [DecidableEq ι] in
lemma chart_eq (hx : X ∈ site (disk c r) J) :
    periodize b c hr h J X - X ∈ site (away c (rad b)) J := by
  apply (site_iff _ _).mpr
  intro i m y hy
  rw [Pi.sub_apply,coeff_sub,periodize_coeff]
  change (wrap b c hr h _).val y - (coeff m (X i)).val y = 0
  rw [wrap_eq _ _ _ _ ((site_iff _ _).mp hx i m)]
  exact sub_eq_zero.mpr (folded_on b c _ rfl hy)

set_option maxHeartbeats 620000 in
set_option synthInstance.maxHeartbeats 110000 in
theorem periodize_lie (hx : X ∈ site (disk c r) J) (hy : Y ∈ site (disk c r) J) :
    periodize b c hr h J (vfBracket (D ι J) X Y) =
      vfBracket (D ι J) (periodize b c hr h J X) (periodize b c hr h J Y) := by
  have hxy := site_mixed (disk_stable c r) X hy
  apply sub_eq_zero.mp
  apply zero_of_support (b:=b) (J:=J) (c:=c) h
  · intro i v
    have he := fields_closed (b:=b) (J:=J) (periodize_per b c hr h X) (periodize_per b c hr h Y)
    rw [Pi.sub_apply,map_sub,periodize_per b c hr h (vfBracket (D ι J) X Y) i v,he i v]
  · exact (site (support b (closedBall (π b c) r)) J).sub_mem (periodize_mem hr h hxy)
      (site_mixed (support_stable _) (periodize b c hr h J X) (periodize_mem hr h hy))
  · have e := (site (away c (rad b)) J).sub_mem (chart_eq hr h hxy)
      (bracket_congr (away_stable c _) (chart_eq hr h hx) (chart_eq hr h hy))
    rw [sub_sub_sub_cancel_right] at e
    exact (site_iff _ _).mp e

theorem localize_lie (hp : X ∈ fields b J) (hq : Y ∈ fields b J)
    (hx : X ∈ site (support b (closedBall (π b c) r)) J)
    (hy : Y ∈ site (support b (closedBall (π b c) r)) J) :
    localize b c hr h J (vfBracket (D ι J) X Y) =
      vfBracket (D ι J) (localize b c hr h J X) (localize b c hr h J Y) := by
  have he := periodize_lie hr h (localize_mem hr h hx) (localize_mem hr h hy)
  rw [periodize_localize hr h hp hx,periodize_localize hr h hq hy] at he
  rw [← he,localize_periodize hr h (site_mixed (disk_stable _ _) _ (localize_mem hr h hy))]

end HaefligerThurston.TorusJets
