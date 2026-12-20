import FirstOrder.CEnvelope
import FirstOrder.AFitsExists
import FirstOrder.AFitsMono

/-! # Simultaneous budgets for a relation and its doubled cycles -/

noncomputable section
namespace HTFirst.C

variable {n : ℕ} {I D T : Type}

/-- Reserve room for a cycle and both components of its diagonal primitive. -/
theorem pair_cost (x : (X n (I × D)).A) (W : (X n (I × (D × Bool))).A) :
    ∃ Q : I × D → ℝ, (∀ z, 1 ≤ Q z) ∧ x ∈ A.Fits (n := n) Q ∧
      W ∈ A.Fits (n := n) (fun z : I × (D × Bool) => Q (z.1, z.2.1)) := by
  obtain ⟨a, ha, hx⟩ := A.fits_exists x
  obtain ⟨b, _, hW⟩ := A.fits_exists W
  let Q (z : I × D) := max (a z) (max (b (z.1, z.2, false)) (b (z.1, z.2, true)))
  have h : a ≤ Q := fun _ => le_max_left _ _
  have h' : b ≤ fun z : I × (D × Bool) => Q (z.1, z.2.1) := by
    rintro ⟨i, j, b'⟩
    cases b'
    · exact (le_max_left _ _).trans (le_max_right _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨Q, fun z => (ha z).trans (h z), A.fits_mono h hx, A.fits_mono h' hW⟩

/-- One budget on the full layout covers the root, the chosen primitive of the
relation, and all the endpoint costs. Each row may choose different bounds. -/
theorem joint_cost {k : ℕ} {E : Fin k → Type} (s t : ∀ c, E c ↪ T) (o : T)
    (z : (X n I).A) (U : (X n (I × T)).A) (Q : ∀ c, I × E c → ℝ) :
    ∃ P : I × T → ℝ, (∀ v, 1 ≤ P v) ∧
      z ∈ A.Fits (n := n) (fun i => P (i, o)) ∧ U ∈ A.Fits (n := n) P ∧
      (∀ c (v : I × E c), Q c v ≤ P (v.1, s c v.2)) ∧
      (∀ c (v : I × E c), Q c v ≤ P (v.1, t c v.2)) := by
  obtain ⟨a, _, hz⟩ := A.fits_exists z
  obtain ⟨b, _, hU⟩ := A.fits_exists U
  obtain ⟨P, hP, h, hs, ht⟩ :=
    envelope s t (fun v : I × T => max (a v.1) (b v)) Q
  have h₁ : a ≤ fun i => P (i, o) := fun i => (le_max_left _ _).trans (h (i, o))
  have h₂ : b ≤ P := fun v => (le_max_right _ _).trans (h v)
  exact ⟨P, hP, A.fits_mono h₁ hz, A.fits_mono h₂ hU, hs, ht⟩

end HTFirst.C
