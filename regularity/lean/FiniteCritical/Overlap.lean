import FiniteCritical.OverlapAssigned

/-!
# Completing the high-derivative step

For V = G₀ H and S = G₀ Φ, the replacement of H by Φ costs one
additional small-small commutator. The fixed actor list is unchanged.
-/

noncomputable section
namespace Critical.Overlap
open Equiv
open scoped commutatorElement

theorem final_identity {G : Type*} [Group G] (G₀ H Φ : G) :
    (G₀ * H) * (G₀ * Φ)⁻¹ = ⁅G₀,H*Φ⁻¹⁆ * (H*Φ⁻¹) := by
  simp [commutatorElement_def,mul_assoc]

def finishCost (r : ℕ) (C B : ℝ) :=
  max 1 (max B (2 * Calculus.cost r + C * (1 + Calculus.cost r)))

/-- The final use of (1)–(2) in support radius one. The threshold depends
only on the derivative order. The two bounds ε/8 are the inputs from
(13) and (21), respectively. -/
theorem finish (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] (r : ℕ) (C B : ℝ) :
    ∃ d D : ℝ, 0 < d ∧ 1 ≤ D ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ d →
      ∀ (G₀ H Φ : Perm X) (F : List (Perm X)) (m : ℕ),
        Small r 1 (ε/8) G₀ → Small r 1 (ε/8) Φ → Small r 1 (C*ε) H →
        Word.Rep (Small r 1 (B*ε)) F m (H*Φ⁻¹) →
        Small r 1 (ε/2) (G₀*Φ) ∧
        Word.Rep (Small r 1 (D*ε)) F (1+m) ((G₀*H)*(G₀*Φ)⁻¹) := by
  have hc := Calculus.cost_ge r
  have hk : 0 < Calculus.cost r := zero_lt_one.trans_le hc
  let D := finishCost r C B
  have hD : 1 ≤ D := le_max_left ..
  have hB : B ≤ D := (le_max_left ..).trans (le_max_right ..)
  have hC : 2 * Calculus.cost r + C * (1 + Calculus.cost r) ≤ D :=
    (le_max_right ..).trans (le_max_right ..)
  refine ⟨1 / (2 * Calculus.cost r), D, by positivity, hD, ?_⟩
  intro ε he hd G₀ H Φ F m hg hp hh hw
  have hs : 2 * Calculus.cost r * ε ≤ 1 := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hd
  have he1 : ε ≤ 1 := by linarith only [hs, he, mul_le_mul_of_nonneg_right hc he]
  have ht : ε/8 ≤ ε := by linarith
  constructor
  · apply (hg.mul hp (ht.trans he1)).mono le_rfl
    have h1 : 1 + Calculus.cost r * (ε/8) ≤ 2 := by linarith only [hs]
    linarith only [he, mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ε/8)]
  have hi := (hp.mono le_rfl ht).inv hs
  have hu : Small r 1 (D*ε) (H * Φ⁻¹) := by
    apply (hh.mul hi hs).mono le_rfl
    have h1 := mul_le_of_le_one_right hk.le hs
    calc
      _ ≤ 2 * Calculus.cost r * ε + C*ε*(1 + Calculus.cost r) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl h1) hh.nonneg)
      _ = (2 * Calculus.cost r + C*(1 + Calculus.cost r))*ε := by ring
      _ ≤ D*ε := mul_le_mul_of_nonneg_right hC he
  have hg' := hg.mono le_rfl (ht.trans (le_mul_of_one_le_left he hD))
  have bracket : Word.Entry (Small r 1 (D*ε)) F G₀ (H*Φ⁻¹) := .inl ⟨hg',hu⟩
  rw [final_identity]
  exact bracket.rep.mul (hw.mono
    (fun _ t => t.mono le_rfl (mul_le_mul_of_nonneg_right hB he)) (fun _ t => t) le_rfl)

end Critical.Overlap

