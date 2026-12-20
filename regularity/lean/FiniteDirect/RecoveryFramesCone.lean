import FiniteDirect.Recovery
import FiniteDirect.LiftFrame
import FiniteDirect.ClosedFill

/-!
# Boundary change of frame along the canonical cone

At each parameter every live cut gives the same right multiplier
from the chosen lift to the prescribed cone. On an active neighborhood
one fixed cut computes that multiplier continuously.
-/
noncomputable section
variable [FiniteDirect.Regularity]

namespace FiniteDirect.Recovery
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms
open FiniteGerms.ReadCut FiniteGerms.LiftFrame Filter Set
open scoped Topology unitInterval

namespace BoundaryFrame

variable {n m k : ℕ} (d : FramedCover n m (Edge k))

/-- The weights of the appended terminal identity, including both ends. -/
def weight (z : Edge k × I) := weights (d.w z.1) z.2

/-- The list chosen in realization. Inactive entries need not be continuous. -/
def seq (z : Edge k × I) : IX (m+1) → FiniteGerms.GL (Model n) :=
  append (d.matched z.1).choose.M

def path (z : Edge k × I) : BGL n := (d.realize z.1).val.2 z.2

lemma path_cell (z : Edge k × I) :
    path d z = (bar (FiniteGerms.GL (Model n))).cell (weight d z) (ratios (seq d z)) :=
  rfl

lemma weight_cont : Continuous (weight d) :=
  (weights_cont m).comp ((d.w.continuous.comp continuous_fst).prodMk continuous_snd)

lemma live {z : Edge k × I} {t : ℝ} {i : IX (m+1)}
    (h : At (weight d z) t i) : active t (path d z) := by
  rw [path_cell]
  exact ⟨i,h⟩

lemma original (z : Edge k × I) (a : IX m) (h : (weight d z).val a.castSucc ≠ 0) :
    seq d z a.castSucc = d.M a z.1 := by
  have hp : (d.w z.1).val a ≠ 0 := by
    intro hz
    exact h (by rw [weight,weights_first,hz,mul_zero])
  rw [seq,append_first]
  exact ((d.matched z.1).choose_spec.1 a hp).2

lemma seq_cont {z : Edge k × I} {i : IX (m+1)} {t : ℝ} (h : At (weight d z) t i) :
    ContinuousAt (fun p => seq d p i) z := by
  cases i using Fin.lastCases with
  | last =>
    simp only [seq,append_last]
    exact continuousAt_const
  | cast a =>
    have hp : (d.w z.1).val a ≠ 0 := by
      intro hz
      exact (at_pos h).ne' (by rw [weight,weights_first,hz,mul_zero])
    have hc := ((d.cM a).continuousAt ((d.isOpen a).mem_nhds
      (d.active _ _ hp))).comp (f := Prod.fst) (continuousAt_fst (p := z))
    apply hc.congr_of_eventuallyEq
    have ho : IsOpen {y | At (weight d y) t a.castSucc} :=
      (at_open _ _).preimage (weight_cont d)
    filter_upwards [ho.mem_nhds h] with y hy using original d y a (at_pos hy).ne'


lemma ratio_at (z : Edge k × I) (F : Frame (path d z))
    {t u : ℝ} {i j : IX (m+1)} (hi : At (weight d z) t i) (hj : At (weight d z) u j) :
    (F.M t)⁻¹ * seq d z i = (F.M u)⁻¹ * seq d z j := by
  have hw := F.agrees (live d hi) (live d hj)
  have he : edge (FiniteGerms.GL (Model n)) t u (path d z) =
      seq d z j * (seq d z i)⁻¹ := by
    rw [path_cell]
    exact edge_cell (ratios (seq d z)) hi hj
  rw [he] at hw
  rw [← hw]
  simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]

lemma exists_ratio (z : Edge k × I) (F : Frame (path d z)) :
    ∃ g : FiniteGerms.GL (Model n),
      ∀ (t : ℝ) (i : IX (m+1)), At (weight d z) t i → g = (F.M t)⁻¹ * seq d z i := by
  obtain ⟨t,ht⟩ := exists_live (bar (FiniteGerms.GL (Model n))) (path d z)
  rw [path_cell] at ht
  obtain ⟨i,hi⟩ := ht
  exact ⟨_, fun u j hj => ratio_at d z F hi hj⟩

/-- The discrepancy is a continuous family on the entire boundary cylinder. -/
theorem ratio (F : ∀ z : Edge k × I, Frame (path d z))
    (hF : ∀ t, ContinuousOn (fun z => (F z).M t) {z | active t (path d z)}) :
    ∃ g : C(Edge k × I,FiniteGerms.GL (Model n)),
      ∀ (z : Edge k × I) (t : ℝ) (i : IX (m+1)),
        At (weight d z) t i → (F z).M t * g z = seq d z i := by
  choose g eq using fun z => exists_ratio d z (F z)
  have hc : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨t,ht⟩ := exists_live (bar (FiniteGerms.GL (Model n))) (path d z)
    rw [path_cell] at ht
    obtain ⟨i,hi⟩ := ht
    have ho : IsOpen {y | At (weight d y) t i} := (at_open _ _).preimage (weight_cont d)
    have hv : {y | active t (path d y)} ∈ 𝓝 z :=
      mem_of_superset (ho.mem_nhds hi) (fun _ hy => live d hy)
    apply (((hF t).continuousAt hv).inv.mul (seq_cont d hi)).congr_of_eventuallyEq
    filter_upwards [ho.mem_nhds hi] with y hy using eq y t i hy
  refine ⟨⟨g,hc⟩,?_⟩
  intro z t i hi
  change (F z).M t * g z = _
  rw [eq z t i hi,mul_inv_cancel_left]

end BoundaryFrame
end FiniteDirect.Recovery
