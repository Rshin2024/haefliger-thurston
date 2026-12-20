import Family.SAngular
import Family.SCombine
import Family.SPoint
import Family.SRadial
import Family.SPhase

/-! # The uniform finite law in dimension 2d

Use a common list of unit vectors for both colors. Its average cancels
the diagonal tensor cost, up to the specified tolerance. Radial averaging
changes a directional phase to the norm phase away from one thin band.
The same angular list controls the mass of that band for every displacement.
-/
noncomputable section
namespace HTFamily
open Filter

theorem tone_exists {d : ℕ} [NeZero d] : ToneExists d := by
  intro C η hC hη
  obtain ⟨B,hB,bound⟩ := s_bound d hC
  have hp : 0 < 6 * B := by linarith
  let ε := η / (6 * B)
  have he : 0 < ε := div_pos hη hp
  obtain ⟨τ,ht,ht',α,ha,hna,θ,hcost,hcap⟩ := s_angular d hC he
  filter_upwards [radial_exists he ht ht'] with n hn
  obtain ⟨β,hb,hnb,ρ,hρ,hcompare⟩ := hn
  apply s_phase_law (fun p : α × β => θ p.1) (fun p => ρ p.2) (fun p => hρ p.2)
  intro A hA z hz
  let f (x : ℝ) := avg (fun i => Real.cos (ρ i * x))
  obtain ⟨w,hw⟩ := s_point ht he hz f (s_cos_bound ρ) hcompare
  have h := s_combine hB (s_cos_bound ρ ‖z‖)
    (fun j => sameCost A (θ j).val) (fun j => sCap τ w (θ j))
    (fun j i => Real.cos (ρ i * inner ℝ (θ j).val z))
    (fun j => bound A hA (θ j)) (hcost A hA) (hcap w) (fun j => hw (θ j))
  exact h.trans_eq (mul_div_cancel₀ η hp.ne')

#print axioms polar_integral
#print axioms tone_exists
end HTFamily
