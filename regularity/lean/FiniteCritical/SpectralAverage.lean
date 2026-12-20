import FiniteCritical.Spectral
import Mathlib.Topology.Algebra.Group.Pointwise

/-! Finite probabilities and the explicit restricted-gap input to (4). -/
noncomputable section
open scoped Pointwise Topology InnerProductSpace
namespace Critical.Spectral

/-- A finitely indexed probability, allowing an actor to occur several times. -/
structure Distribution (G : Type*) where
  ι : Type
  [finiteIndex : Fintype ι]
  [nonempty : Nonempty ι]
  w : ι → ℝ
  actor : ι → G
  nonneg : ∀ i, 0 ≤ w i
  mass : ∑ i, w i = 1

attribute [instance] Distribution.finiteIndex Distribution.nonempty

namespace Distribution
variable {G : Type*} [Monoid G]

def point (a : G) : Distribution G where
  ι := Unit
  w := fun _ => 1
  actor := fun _ => a
  nonneg _ := zero_le_one
  mass := by simp

def convolve (p q : Distribution G) : Distribution G where
  ι := p.ι × q.ι
  w z := p.w z.1 * q.w z.2
  actor z := p.actor z.1 * q.actor z.2
  nonneg z := mul_nonneg (p.nonneg _) (q.nonneg _)
  mass := by
    rw [Fintype.sum_prod_type]
    exact (Fintype.sum_mul_sum p.w q.w).symm.trans (by rw [p.mass, q.mass, mul_one])

def steps (p : Distribution G) : ℕ → Distribution G
  | 0 => point 1
  | m+1 => (steps p m).convolve p

/-- The membership statement retains words of zero probability as well. -/
theorem steps_mem (p : Distribution G) {V : Set G} (h : ∀ i, p.actor i ∈ V)
    (m : ℕ) : ∀ i, (p.steps m).actor i ∈ V ^ m := by
  induction m with
  | zero =>
    rw [steps, pow_zero]
    intro i
    exact Set.mem_one.mpr rfl
  | succ m ih =>
    rw [steps, pow_succ]
    intro i
    exact Set.mul_mem_mul (ih i.1) (h i.2)

section Operators
variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
   (π : G →* (E →L[𝕜] E))

def average (p : Distribution G) : E →L[𝕜] E :=
  ∑ i, (p.w i : 𝕜) • π (p.actor i)

theorem average_convolve (p q : Distribution G) :
    average π (p.convolve q) = average π p * average π q := by
  rw [average, average, average, Fintype.sum_mul_sum]
  change (∑ z : p.ι × q.ι, ((p.w z.1 * q.w z.2 : ℝ) : 𝕜) • π (p.actor z.1 * q.actor z.2)) = _
  rw [Fintype.sum_prod_type]
  simp only [map_mul, smul_mul_smul_comm]

theorem average_steps (p : Distribution G) (m : ℕ) :
    average π (p.steps m) = average π p ^ m := by
  induction m with
  | zero =>
    rw [steps, pow_zero, average]
    change (∑ _i : Unit, ((1 : ℝ) : 𝕜) • π 1) = 1
    simp
  | succ m ih => rw [steps, pow_succ, average_convolve, ih]

end Operators
end Distribution

section Group
variable {G : Type*} [Group G]

/-- The symmetric uniform distribution on a nonempty finite list and its inverses. -/
def Distribution.symmetric {n : ℕ} (hn : 0 < n) (T : Fin n → G) : Distribution G where
  ι := Fin n × Bool
  nonempty := ⟨⟨⟨0, hn⟩, false⟩⟩
  w := fun _ => (n * 2 : ℝ)⁻¹
  actor := fun z => if z.2 then T z.1 else (T z.1)⁻¹
  nonneg _ := by positivity
  mass := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity : (n * 2 : ℝ) ≠ 0)

theorem Distribution.symmetric_mem {n : ℕ} {T : Fin n → G} {V : Set G}
    (hn : 0 < n) (hs : V⁻¹ = V) (h : ∀ i, T i ∈ V) :
    ∀ i, (Distribution.symmetric hn T).actor i ∈ V := by
  rintro ⟨j, b⟩
  change (if b then T j else (T j)⁻¹) ∈ V
  split
  · exact h _
  · have he : (T j)⁻¹ ∈ V⁻¹ := by simpa using h j
    rwa [hs] at he

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem symmetric_power_neighborhood {U : Set G} (hU : U ∈ 𝓝 1) (m : ℕ) :
    ∃ V ∈ 𝓝 (1 : G), V⁻¹ = V ∧ V ^ m ⊆ U := by
  induction m generalizing U with
  | zero =>
    exact ⟨Set.univ, Filter.univ_mem, by simp, by rw [pow_zero, Set.one_subset]; exact mem_of_mem_nhds hU⟩
  | succ m ih =>
    obtain ⟨W, hw, _, hs, hmul⟩ := exists_closed_nhds_one_inv_eq_mul_subset hU
    obtain ⟨V, hv, hvs, hp⟩ := ih hw
    refine ⟨V ∩ W, Filter.inter_mem hv hw, ?_, ?_⟩
    · rw [show (V ∩ W)⁻¹ = V⁻¹ ∩ W⁻¹ from rfl, hvs, hs]
    · rw [pow_succ]
      exact (Set.mul_subset_mul ((Set.pow_subset_pow_left Set.inter_subset_left).trans hp)
        Set.inter_subset_right).trans hmul
end Group

section BISG
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {π : G →* (E →L[𝕜] E)}

/-- The analytic input from Boutonnet–Ioana–Salehi Golsefidy, Corollary C,
specialized to the whole compact homogeneous space. A strict bound for nonzero
vectors implies the weak inequality here. The ambient group can also be
the dense subgroup with its induced topology. -/
def BISGInput (π : G →* (E →L[𝕜] E)) : Prop :=
  ∀ U ∈ 𝓝 (1 : G), ∃ (n : ℕ) (hn : 0 < n) (T : Fin n → G),
    (∀ i, T i ∈ U) ∧ RestrictedGap (Distribution.average π (Distribution.symmetric hn T)) (1/2)

/-- Amplification with all resulting words inside the specified neighborhood.
The neighborhood supplied to the spectral input depends on the power. -/
theorem BISGInput.amplified (hgap : BISGInput π) {U : Set G} (hU : U ∈ 𝓝 1)
    {b : ℝ} (hb : 0 < b) :
    ∃ (p : Distribution G) (R K : E →L[𝕜] E), (∀ i, p.actor i ∈ U) ∧
      p.average π = R + K ∧ ‖R‖ ≤ b ∧ HasFiniteRank K := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hb (by norm_num : (1/2 : ℝ) < 1)
  obtain ⟨V, hV, hs, hv⟩ := symmetric_power_neighborhood hU m
  obtain ⟨n, hn, T, ht, hg⟩ := hgap V hV
  let q := Distribution.symmetric hn T
  obtain ⟨R, K, he, hR, hK⟩ := hg.power (by norm_num) m
  refine ⟨q.steps m, R, K, fun i => hv (q.steps_mem
    (Distribution.symmetric_mem hn hs ht) m i), ?_, hR.trans hm.le, hK⟩
  rw [Distribution.average_steps]
  exact he

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Powered finite average followed by extension and restriction on charts.
An actor realization is needed only on the neighborhood actually used. -/
theorem BISGInput.chart (hgap : BISGInput π) {U : Set G} (hU : U ∈ 𝓝 1)
    {b : ℝ} (hb : 0 < b)
    (A : E →L[𝕜] F) (B : F →L[𝕜] E) (ha : ‖A‖ ≤ 1) (hb' : ‖B‖ ≤ 1) :
    ∃ (p : Distribution G) (R K : F →L[𝕜] F), (∀ i, p.actor i ∈ U) ∧
      (∑ i, (p.w i : 𝕜) • A.comp ((π (p.actor i)).comp B)) = R + K ∧
      ‖R‖ ≤ b ∧ HasFiniteRank K := by
  obtain ⟨p, R, K, hp, h, hR, hK⟩ := hgap.amplified hU hb
  obtain ⟨he, hr, hk⟩ := compress h hK hR A B ha hb'
  refine ⟨p, _, _, hp, ?_, hr, hk⟩
  rw [← he]
  ext x
  simp only [Distribution.average, sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    map_sum, map_smul]
end BISG

end Critical.Spectral

