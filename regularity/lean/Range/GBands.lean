import Range.GUniform
import Range.GCellChart

/-! # A single mesh and nested margins independent of the parameter word -/
noncomputable section
namespace HTRange.Geo
open FiniteTransport HTRange.R

variable {p n r B : ℕ} {D : ArrowData p n r B} {W : Shape p B → Set (Set (E n))}
    (C : Coherent D p) (A : AtomSystem D.K W (fun {_ _} a => (D.chart a).f ()))

/-- The index counts the remaining positions up to maximal degree.
At stage j the inner margin is four times the outer radius at j+1. -/
structure Bands where
  a : ℕ → ℝ
  pos : ∀ i, 0 < a i
  mono : Antitone a
  fit : ∀ j h, h ≤ p → ∀ α : Flag p B h, ∀ t : Δ h,
    ∃ V : A.ι α.first → Set (E n), (∀ i, BallUnion r (V i)) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      (∀ i x, x ∈ (A.P α.first).part i → ∀ y, dist y ((C.F α).f t x) < 4 * a (j+1) → y ∈ V i) ∧
      (∀ i y, y ∈ V i → ∃ x ∈ (A.P α.first).part i, dist y ((C.F α).f t x) < a j)

theorem Coherent.bands (hr : 1 ≤ r) : Nonempty (Bands C A) := by
  choose ε he hu fit using fun z : {a : ℝ // 0 < a} => C.margins A hr z.val z.property
  let next (z : {a : ℝ // 0 < a}) : {a : ℝ // 0 < a} := ⟨ε z / 4,by linarith [he z]⟩
  let b : ℕ → {a : ℝ // 0 < a} := Nat.rec ⟨1,one_pos⟩ (fun _ z => next z)
  refine ⟨⟨fun i => (b i).val,fun i => (b i).property,?_,?_⟩⟩
  · apply antitone_nat_of_succ_le
    intro i
    change ε (b i) / 4 ≤ (b i).val
    linarith [hu (b i),he (b i)]
  · intro j h hh α t
    rw [show 4 * (b (j+1)).val = ε (b j) from
      show 4 * (ε (b j) / 4) = ε (b j) by ring]
    exact fit (b j) h hh α t

variable {C A}

theorem Bands.mesh (d : Bands C A) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ k, ∀ c : SmallCell p B ρ k,
      ∀ s t : Δ k, ∀ x ∈ D.K c.first,
        dist ((C.read c).f s x) ((C.read c).f t x) < d.a (p-k+1) := by
  obtain ⟨u,hu,move⟩ := C.motion _ (d.pos (p+1))
  refine ⟨u/2,half_pos hu,?_⟩
  intro k c s t x hx
  have spread := c.val.spread (η := u)
    (fun i j => lt_of_le_of_lt (c.property.2.2 i j) (half_lt_self hu)) s t
  exact (move _ c.property.1 c.val.γ _ _ spread x hx).trans_le (d.mono (by omega))

end HTRange.Geo
