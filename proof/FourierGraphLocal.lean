import FourierGraphSheet
/-!
# Local smooth models at every point, including all seams
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

namespace Sheet
open Filter
variable {X : Type} {c d b : ι→ℝ} {x y : Space ι} {r : ℝ}

variable {Y : Type} {w : (ι→ℤ)→X} {f : X→Space ι→Y}

def stitch (c : ι→ℝ) (w : (ι→ℤ)→X) (f : X→Space ι→Y) :=
  fun x => f (w (index c x)) x

def Agree (c : ι→ℝ) (r : ℝ) (f : X→Space ι→Y) :=
  ∀ x, project x∈seam c r → ∀ i j, f i x=f j x

lemma enlarge {R : ℝ} (e : project x∈seam c r) (h : ‖y-x‖ ≤ R) :
    project y∈seam c (r+R) := by
  obtain ⟨i,a,ha,hv⟩ := Set.mem_iUnion.mp e
  let d := y i-x i
  have hd : |d|≤R := by
    rw [←Real.norm_eq_abs];exact (PiLp.norm_apply_le (y-x) i).trans h
  refine Set.mem_iUnion.mpr ⟨i,a+d,?_,?_⟩
  · change ((a:ℝ):UnitAddCircle) = ((x i:ℝ):UnitAddCircle) at ha
    change ((a+d:ℝ):UnitAddCircle) = ((y i:ℝ):UnitAddCircle)
    rw [AddCircle.coe_add,ha,←AddCircle.coe_add]
    exact congrArg circle (show x i+d=y i by unfold d;abel)
  · rw [add_sub_right_comm]
    exact (abs_add_le _ _).trans (add_le_add hv hd)

lemma index_local (hr : 0<r) (e : project x∉seam c r) :
    ∀ᶠ y in 𝓝 x, index c y=index c x := by
  filter_upwards [Metric.ball_mem_nhds x hr] with y hy
  rw [Metric.mem_ball,dist_comm,dist_eq_norm] at hy
  exact (crossing c hy.le).resolve_right e

lemma seam_local (hr : 0<r) (e : project x∈seam c (r/2)) :
    ∀ᶠ y in 𝓝 x, project y∈seam c r := by
  filter_upwards [Metric.ball_mem_nhds x (half_pos hr)] with y hy
  rw [Metric.mem_ball,dist_eq_norm] at hy
  have a := enlarge e hy.le
  rwa [add_halves] at a

lemma Agree.local_eq (u : Agree c r f) (w : (ι→ℤ)→X) (hr : 0<r) (x : Space ι) :
    stitch c w f =ᶠ[𝓝 x] f (w (index c x)) := by
  by_cases e : project x∈seam c (r/2)
  · filter_upwards [seam_local hr e] with y hy
    exact u y hy _ _
  · filter_upwards [index_local (half_pos hr) e] with y hy
    rw [stitch,hy]

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma Agree.smooth (u : Agree c r f) (hr : 0<r)
    (h : ∀ i, ContDiff ℝ ∞ (f i)) : ContDiff ℝ ∞ (stitch c w f) := by
  rw [contDiff_iff_contDiffAt]
  exact fun x => (h _).contDiffAt.congr_of_eventuallyEq (u.local_eq w hr x)

lemma Agree.size {n : ℕ} {C : ℝ} (u : Agree c r f) (hr : 0<r)
    (h : ∀ i, Rapid.Size (f i) n C) : Rapid.Size (stitch c w f) n C := by
  intro x j e
  rw [((u.local_eq w hr x).iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
  exact h _ _ _ e

end Sheet

end HaefligerThurston.Fourier.Graph
