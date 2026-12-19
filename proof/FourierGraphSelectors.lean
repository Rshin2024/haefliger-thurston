import FourierGraphBump
/-!
# The actual binary selectors on closed coordinate collars
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open Diagram.Grid Real Filter
variable {J : Type} {j : ι} {c r : ℝ}

def collarAt (j : ι) (c r : ℝ) := {x : Ω ι | collar c r (x j)}
def weightAt (j : ι) (c r : ℝ) : Knob ι := fun x => button c r (x j)

lemma button_smooth (hr : 0<r) (he : r≤1/8) :
    ContDiff ℝ ∞ (fun x => (button c r (circle x)).val) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let k := ⌊x-c+1/2⌋
  have hk : |x-k-c|<3/4 := by
    have a : (k:ℝ)≤x-c+1/2 := Int.floor_le _
    have b : x-c+1/2<(k:ℝ)+1 := Int.lt_floor_add_one _
    rw [abs_lt];constructor <;> linarith
  have h : Continuous (fun y : ℝ => |y-(k:ℝ)-c|) :=
    ((continuous_id.sub continuous_const).sub continuous_const).abs
  have hv := h.continuousAt.eventually (gt_mem_nhds hk)
  have hc := (smooth_Cut c r).comp (contDiff_id.sub (contDiff_const (c:=(k:ℝ))))
  apply hc.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hv] with y hy
  have q := formula hr he hy
  rw [circle_sub] at q
  exact q

lemma smooth_weight (j : ι) (c : ℝ) (hr : 0<r) (he : r≤1/8) :
    SmoothWeight (weightAt j c r) :=
  (button_smooth (c:=c) hr he).comp (EuclideanSpace.proj (𝕜:=ℝ) j).contDiff

structure Spaced (c : J→ℝ) (r : ℝ) : Prop where
  pos : 0<r
  small : r≤1/8
  apart : ∀ i j, i≠j → ∀ k : ℤ, 3*r < |c i-c j+k|

namespace Spaced
variable {c : J→ℝ} (h : Spaced c r)
include h

lemma on (i : J) {x : Ω ι} (e : x∈collarAt j (c i) r) :
    (weightAt j (c i) r x).val = 1 := by
  obtain ⟨y,hy,he⟩ := e
  rw [weightAt,←hy,formula h.pos h.small (he.trans_lt (h.small.trans_lt (by norm_num)))]
  exact cut_one h.pos he

lemma off (u v : J) (e : v≠u) {x : Ω ι} (hx : x∈collarAt j (c v) r) :
    (weightAt j (c u) r x).val = 0 := by
  obtain ⟨y,hy,he⟩ := hx
  have a : ¬collar (c u) (2*r) (x j) := by
    rintro ⟨z,hz,hh⟩
    obtain ⟨k,hk⟩ := integers (hz.trans hy.symm)
    have hv := h.apart v u e k
    rw [hk] at hv
    have hy := abs_le.mp he
    have hz := abs_le.mp hh
    exact hv.not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
  rw [weightAt,button,dite_eq_right a]

def selectors (h : Spaced c r) (j : ι) : Selectors (Ω ι) J where
  region i := collarAt j (c i) r
  weight i := weightAt j (c i) r
  high i _ e := h.on i e
  low u v e _ a := h.off u v e a

lemma valid [Fintype J] (j : ι) :
    ∀ w∈(h.selectors j).weights, SmoothWeight w := by
  intro w hw
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
  exact smooth_weight _ _ h.pos h.small

end Spaced

end HaefligerThurston.Fourier.Graph
