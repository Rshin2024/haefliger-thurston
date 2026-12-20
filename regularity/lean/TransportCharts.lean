import TransportStatement
import PathsAuditCorners

/-! Recover the normalized diffeomorphism plot by transporting
from the last vertex, using the transport laws for the inverse. -/
noncomputable section
namespace SmoothTransport
open HaefligerThurston
open AffinePlot (Admits Point Plot Param)
open scoped ContDiff Topology Classical
open Filter
variable {n k : ℕ}

namespace Valid
variable {T : Data n k} (h : Valid T)

include h in
lemma continuous_smooth (a b : Δ k) : ContDiff ℝ ∞ (T a b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨U,o,f,s,e⟩ := h.smooth a b x
  let j := fun y : E n => (b.val,y)
  have d : ContDiff ℝ ∞ j := contDiff_const.prodMk contDiff_id
  apply ((s.contDiffAt o).comp x d.contDiffAt).congr_of_eventuallyEq
  filter_upwards [d.continuous.continuousAt.preimage_mem_nhds o] with y hy
  exact (e b y hy).symm

def perm (a b : Δ k) : Equiv.Perm (E n) where
  toFun := T a b
  invFun := T b a
  left_inv x := (h.composition a b a x).trans (h.identity a x)
  right_inv x := (h.composition b a b x).trans (h.identity b x)

def arrow (a b : Δ k) : Rapid.Diff (E n) :=
  ⟨h.perm a b,h.continuous_smooth a b,h.continuous_smooth b a,
    h.support.choose,h.support.choose_spec a b⟩

def plot : Plot (E n) k where
  val b := h.arrow (AffinePlot.last k) b
  based := Subtype.ext (Equiv.ext (h.identity _))
  smooth := Paths.Audit.corners_iff.mp ⟨⟨h.support.choose,fun b =>
    h.support.choose_spec _ b⟩,fun b x => h.smooth _ b x⟩

end Valid
end SmoothTransport
