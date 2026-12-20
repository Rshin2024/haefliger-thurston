import Range.GCollar
import Range.GGlue
import Range.GMotion
import Range.GPivot
import Range.GFlag

/-! # Coherent chart embeddings through parameter dimension strictly below n -/
noncomputable section
namespace HTRange.Geo
open FiniteTransport

/-- The boundary jets are determined by values on the dense slot interiors.
The collar construction then shrinks targets before separating their centers. -/
theorem extend {n r : ℕ} : SimplexExtension n r := by
  intro h K hr hh hk hd cov F hf agree
  let _ : NeZero n := ⟨Nat.ne_of_gt (Nat.zero_le h |>.trans_lt hh)⟩
  obtain ⟨f,hf₀,he,sc,flat⟩ := pivot_extension hr F hf agree
  have pos : ∀ t ∈ rim h, ∀ x ∈ K, ∃ a : ℝ, 0 < a ∧
      fderiv ℝ (f t) x = a • ContinuousLinearMap.id ℝ (E n) := by
    rintro t ⟨i,hi⟩ x hx
    rw [fderiv_eq hr hd (hf₀.regular t) ((F i).jets.regular t) (he t i hi) hx]
    exact (hf i).scalar t x hx
  have inj : ∀ t ∈ rim h, Set.InjOn (f t) K := by
    rintro t ⟨i,hi⟩ x hx y hy eq
    rw [he t i hi hx,he t i hi hy] at eq
    exact (F i).inj t hx hy eq
  let a : Field r h K := ⟨f,hf₀,sc,flat,pos,inj⟩
  obtain ⟨m,P,⟨D⟩⟩ := a.collar hr hk cov
  obtain ⟨B⟩ := D.motion hh
  obtain ⟨G,hG,edge⟩ := B.finish hr hk
  exact ⟨G,hG,fun t i hi x hx => (edge t ⟨i,hi⟩ hx).trans (he t i hi hx)⟩

theorem coherent {p n r B : ℕ} (D : ArrowData p n r B) (hr : 1 ≤ r) (hp : p < n) :
    Nonempty (Coherent D) :=
  coherent_of_extend D hr hp extend

#print axioms extend
#print axioms coherent
end HTRange.Geo
