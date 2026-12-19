import TransportCharts

/-! The inverse constructions are literal on all endpoints. -/
noncomputable section
namespace SmoothTransport
open HaefligerThurston
open AffinePlot (Admits Point Plot Param)
open scoped ContDiff Topology Classical
open Filter
variable {n k : ℕ}

def transport (x : Plot (E n) k) : Data n k :=
  fun a b => Rapid.act (x.val b * (x.val a)⁻¹)

lemma valid (x : Plot (E n) k) : Valid (transport x) := by
  constructor
  · intro a z
    rw [transport,mul_inv_cancel]
    rfl
  · intro a b c z
    change (x.val c * (x.val b)⁻¹) • ((x.val b * (x.val a)⁻¹) • z) = _
    rw [←mul_smul,←mul_assoc,inv_mul_cancel_right]
    rfl
  · obtain ⟨r,h⟩ := x.support
    refine ⟨r,fun a b z hz => ?_⟩
    exact (h b).mul (h a).inv z (by rwa [max_self])
  intro a
  exact (Paths.Audit.corners (x.smooth.right (x.val a)⁻¹)).2

lemma transport_plot {T : Data n k} (h : Valid T) : transport h.plot = T := by
  funext a b z
  exact h.composition a (AffinePlot.last k) b z

lemma injective : Function.Injective (transport (n:=n) (k:=k)) := by
  intro x y h
  apply Plot.ext_smul
  intro t z
  have e := congrFun (congrFun (congrFun h (AffinePlot.last k)) t) z
  change Rapid.act (x.val t * (x.val (AffinePlot.last k))⁻¹) z =
    Rapid.act (y.val t * (y.val (AffinePlot.last k))⁻¹) z at e
  rw [x.based,y.based,inv_one,mul_one,mul_one] at e
  exact e

lemma valid_iff (T : Data n k) : Valid T ↔ ∃ x : Plot (E n) k, T = transport x :=
  ⟨fun h => ⟨h.plot,(transport_plot h).symm⟩,by rintro ⟨x,rfl⟩;exact valid _⟩

end SmoothTransport
