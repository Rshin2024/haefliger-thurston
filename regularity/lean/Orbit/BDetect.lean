import Orbit.BWitness
import Orbit.BFaces

/-! # The normalized determinant bar cochain -/
noncomputable section
namespace HTOrbit.B

variable {d : Shape} {G : Type} [Group G] {F : I d → G} {flatG : G → Prop}

theorem Test.detect (T : Test (d := d) F flatG)
    (hc : ∀ i j, F i * F j = F j * F i) : Detect (d := d) F flatG := by
  let r := ∑' x, (T.b x)^d.n
  have hr : r ≠ 0 := T.mass
  refine ⟨fun b => T.cup b / r, ?_, ?_, ?_⟩
  · intro b
    simp only [← mul_div_assoc, ← Finset.sum_div, T.cup_face, zero_div]
  · intro σ
    change T.cup (F ∘ σ) / r = _
    rw [T.cup_perm hc]
    split
    · exact div_self hr
    · exact zero_div _
  · intro b h
    change T.cup b / r = 0
    rw [T.cup_zero b h, zero_div]

end HTOrbit.B
