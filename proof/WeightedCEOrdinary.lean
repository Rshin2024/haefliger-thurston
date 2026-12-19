import WeightedCESpectrum
import WeightedCETensorMark

/-!
# A basis comparison before taking exterior powers of supported fields

This constructor derives the framed exterior-row estimates from the
ordinary tensor row and a slotwise action of the ring generators.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open Grading Words Tensor
open scoped TensorProduct

variable {M : Type} [LieRing M] [LieAlgebra ℚ M] {G : Grading M}
  {I O J : Submodule ℚ M} {n q : ℕ} {α : Type}
  {L : ℤ → Type} [∀ b, LieRing (L b)] [∀ b, LieAlgebra ℚ (L b)]
  {P B : ∀ b, Submodule ℚ (L b)}
  {S : ∀ b, Semidirect (P b) (B b)} {Q : ∀ b, Preliminary I O J (B b)}
  {D : Words G S Q α}

abbrev tensorRange (G : Grading M) (Q : ∀ b, Preliminary I O J (B b)) (q : ℕ) (b r w : ℤ) :=
  high (fields G Q b (r+w)) (fields G Q b r) q

structure OrdinaryBasis (D : Words G S Q α) (R : Scheme S (q+1) n) where
  compare : ∀ b, Specialization (P b) (B b) R.C (R.T b) (q+1)
  uses : ∀ b, R.model b = Tensor.realize (S b) (compare b)
  spectrum : Spectrum R.T (Fin (q+1))
  gen : Subring.closure (Spectrum.generators R.R spectrum) = ⊤
  label : R.ι → α
  degree : ∀ i, D.deg (label i) = R.C.i i
  frames : ∀ j, ∃ s : Finset R.ι, (∀ i ∈ s, R.C.i i = D.deg j) ∧
    ∀ b : ℤ, 1 ≤ b → ∀ r : ℤ, 1 ≤ r → ∀ w : ℤ, 0 ≤ w →
      ∀ v ∈ tensorRange G Q q b r w,
        (compare b).lift (D.poly b j ⊗ₜ[ℚ] v) ∈
          basicInputs R (Spectrum.tracks R.R spectrum) s b r w
  decode : ∀ i, ∀ b : ℤ, 1 ≤ b → ∀ r : ℤ, 1 ≤ r → ∀ w : ℤ, 0 ≤ w →
    ∀ y ∈ (Spectrum.tracks R.R spectrum).Y b r w,
      ∃ v ∈ tensorRange G Q q b r w, (compare b).lower (Bal.pair R.R (R.C.b i) y) =
        D.poly b (label i) ⊗ₜ[ℚ] v

variable {R : Scheme S (q+1) n}

def OrdinaryBasis.exterior (E : OrdinaryBasis D R) : BasisRows D R where
  A := Spectrum.tracks R.R E.spectrum
  generators := Spectrum.generators R.R E.spectrum
  gen := E.gen
  test := fun _ h => Spectrum.basic_cost h
  label := E.label
  degree := E.degree
  frames := by
    intro j
    obtain ⟨s,hs,h⟩ := E.frames j
    refine ⟨s,hs,?_⟩
    intro b hb r hr w hw z hz
    obtain ⟨u,hu,rfl⟩ := hz
    change (R.model b).lift (D.poly b j * u) ∈ _
    rw [E.uses]
    change (E.compare b).lift (includeCell (S b) (q+1) (D.poly b j * u)) ∈ _
    rw [include_pair (S b) (D.in_P b j) (supported hw hu)]
    exact h b hb r hr w hw _ (section_high hu)
  decode := by
    intro i b hb r hr w hw y hy
    obtain ⟨v,hv,e⟩ := E.decode i b hb r hr w hw y hy
    rw [E.uses]
    change joinCell ((E.compare b).lower (Bal.pair R.R (R.C.b i) y)) ∈ _
    rw [e,join_pair]
    exact D.page_mem (project_high hv)

theorem basis_model_of_ordinary (R : Family S n)
    (frames : ∀ q (hq : q < n), OrdinaryBasis D (R.rows q hq)) :
    HasBasisModel G I O J n :=
  .mk (X := L) ⟨P,B,S,R,Q,α,D,fun q hq => (frames q hq).exterior⟩

end
end HaefligerThurston.WeightedCE
