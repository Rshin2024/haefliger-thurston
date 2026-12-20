import Range.GLocal

/-! Coherent charts pulled back to the parameter simplices of native cells. -/
noncomputable section
namespace HTRange.Geo
open FiniteTransport HTRange.R

variable {p n r B : ℕ} {D : ArrowData p n r B} (C : Coherent D p)
    {ρ : ℝ} {k m : ℕ}

/-- Read the chart of the active flag at the barycentric parameter of the cell. -/
def Coherent.read (c : SmallCell p B ρ k) : ChartOn r (Δ k) (D.K c.first) :=
  precomp (C.F c.val.γ) c.val.param c.val.param_cont

theorem Coherent.read_apply (c : SmallCell p B ρ k) (t : Δ k) (x : E n) :
    (C.read c).f t x = (C.F c.val.γ).f (c.val.param t) x := rfl

/-- The selected subflag and the initial arrow are the ones used by restriction. -/
theorem Coherent.read_face (c : SmallCell p B ρ k) (e : Fin (m+1) ↪o Fin (k+1))
    (t : Δ m) (x : E n) (hx : x ∈ D.K c.first) :
    (C.read c).f (stdSimplex.map e t) x =
      (C.read (c.sub e)).f t ((D.chart (c.arrow e)).f () x) := by
  rw [C.read_apply, ← c.val.param_sub e t]
  exact C.restrict c.property.1 c.val.γ (c.val.pick e) ((c.val.sub e).param t) x hx

theorem Coherent.read_constant (c : SmallCell p B ρ k) (h : D.Inclusions c.val.γ)
    (t : Δ k) (x : E n) (_hx : x ∈ D.K c.first) :
    (C.read c).f t x = x :=
  C.constant c.val.γ h (c.val.param t) x

theorem Coherent.read_vertex (c : SmallCell p B ρ 0) (h : c.val.h = 0)
    (t : Δ 0) (x : E n) (hx : x ∈ D.K c.first) :
    (C.read c).f t x = x := by
  apply C.read_constant c _ t x hx
  intro i j hij y hy
  obtain rfl : i = j := by omega
  rw [c.val.γ.refl]
  exact D.id _ _ hy

end HTRange.Geo
