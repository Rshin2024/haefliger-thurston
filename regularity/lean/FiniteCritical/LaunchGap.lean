import FiniteCritical.SpectralProjective

/-! Transport a restricted gap to the affine matrix realization. Local lifts
suffice and there is no need for a multiplicative section of the projective group.
The operators need only form a monoid. -/
noncomputable section
namespace Critical.Launch
open Filter Spectral
open scoped Topology

variable {G H : Type*} [Group G] [Group H]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {π : G →* (V →L[ℝ] V)} {σ : H →* (V →L[ℝ] V)}

theorem operator_inv {a : G} {b : H} (e : π a = σ b) : π a⁻¹ = σ b⁻¹ := by
  calc
    _ = π a⁻¹ * (σ b * σ b⁻¹) := by rw [← map_mul,mul_inv_cancel,map_one,mul_one]
    _ = (π a⁻¹ * π a) * σ b⁻¹ := by rw [e,mul_assoc]
    _ = _ := by rw [← map_mul,inv_mul_cancel,map_one,one_mul]

theorem symmetric_eq {n : ℕ} (hn : 0 < n) (a : Fin n → G) (b : Fin n → H)
    (h : ∀ i, π (a i) = σ (b i)) :
    Distribution.average π (Distribution.symmetric hn a) =
      Distribution.average σ (Distribution.symmetric hn b) := by
  unfold Distribution.average
  change (∑ z : Fin n × Bool, (n * 2 : ℝ)⁻¹ • π
      (if z.2 then a z.1 else (a z.1)⁻¹)) =
    (∑ z : Fin n × Bool, (n * 2 : ℝ)⁻¹ • σ
      (if z.2 then b z.1 else (b z.1)⁻¹))
  apply Finset.sum_congr rfl
  rintro ⟨i,t⟩ _
  cases t with
  | false => exact congrArg (fun u : V →L[ℝ] V => (n * 2 : ℝ)⁻¹ • u) (operator_inv (h i))
  | true => exact congrArg (fun u : V →L[ℝ] V => (n * 2 : ℝ)⁻¹ • u) (h i)

variable [TopologicalSpace G] [TopologicalSpace H]

/-- Change the group of parameters, for instance from a dense subgroup of
the projective group to matrices representing chosen elements near the identity. -/
theorem gap_of_local_lifts (hgap : BISGInput σ)
    (h : ∀ U ∈ 𝓝 (1 : G), ∀ᶠ b in 𝓝 (1 : H), ∃ a ∈ U, π a = σ b) :
    BISGInput π := by
  intro U hU
  obtain ⟨n,hn,T,hT,q⟩ := hgap _ (h U hU)
  choose A ha he using fun i => (show ∃ a ∈ U, π a = σ (T i) from hT i)
  refine ⟨n,hn,A,ha,?_⟩
  rw [symmetric_eq hn A T he]
  exact q

theorem gap_of_hom (i : H →* G) (hi : ContinuousAt i 1)
    (hgap : BISGInput (π.comp i)) : BISGInput π := by
  apply gap_of_local_lifts hgap
  intro U hU
  have h : Tendsto i (𝓝 1) (𝓝 1) := by simpa only [map_one] using hi.tendsto
  filter_upwards [h hU] with b hb
  exact ⟨i b, hb, rfl⟩

end Critical.Launch
