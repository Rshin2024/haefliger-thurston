import Peak.SAngular
import Peak.SCombine
import Peak.SPoint
import Peak.SRadial
import Peak.SPhase
import Peak.SMoments

/-! # Simultaneous phase, polar and far-band estimates

The finite sample space inside a band is independent of its index.
Only the frequencies depend on the band, allowing arbitrary masks that
do not use the phase, direction, radius or color of its sampled tone. -/
noncomputable section
namespace Peak
open Filter

private lemma avg_one_bound {α : Type} [Fintype α] [Nonempty α]
    (f : α → ℝ) (hf : ∀ a, f a ≤ 1) : avg f ≤ 1 := by
  have hc : (0:ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [avg, div_le_iff₀ hc, one_mul]
  exact (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i)).trans_eq (by simp)

private lemma avg_cos_bound {β : Type} [Fintype β] [Nonempty β]
    (ρ : β → ℝ) (x : ℝ) :
    |avg (fun b => Real.cos (ρ b * x))| ≤ 1 := by
  unfold avg
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card β) : (0:ℝ) ≤ _)]
  refine (div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
    (Nat.cast_nonneg _)).trans ?_
  exact avg_one_bound (fun b => |Real.cos (ρ b * x)|) (fun _ => Real.abs_cos_le_one _)

private lemma avg_left_prod {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    (f : α → ℝ) : avg (fun i : α × β => f i.1) = avg f := by
  have hb : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [mul_comm (Fintype.card α : ℝ), mul_div_mul_left _ _ hb]

theorem tone_exists (d : Shape) : ToneExists d := by
  intro C η hC hη
  obtain ⟨B,hB,hbound⟩ := s_bound d hC
  have hb : 1 ≤ 3 * B := by linarith
  let ε := η / (3 * B)
  have he : 0 < ε := div_pos hη (zero_lt_one.trans_le hb)
  have heη : ε ≤ η := div_le_self hη.le hb
  obtain ⟨τ,ht,ht',α,ha,hna,θ,hpower,hcap⟩ := s_angular d hC he
  filter_upwards [eventually_gt_atTop (0:ℕ), radial_exists hC he ht ht'] with n hn hr
  obtain ⟨β,hβ,hne,ρ,hρ,hcos⟩ := hr
  let _ : NeZero n := ⟨hn.ne'⟩
  apply s_phase_law (fun a : α × β => θ a.1) (fun k a => ρ k a.2) hη
    (fun k a => hρ k a.2)
  · intro A hA
    rw [avg_left_prod (β := β) (fun a => sPower A (θ a).val)]
    exact (hpower A hA).trans heη
  intro A D hA hD z hz
  let mask (k : Fin n) := 1 ≤ band n k.val * ‖z‖
  let _ : DecidablePred mask := fun k => inferInstanceAs (Decidable (1 ≤ band n k.val * ‖z‖))
  let f (x : ℝ) := avg (fun k : Fin n =>
    if mask k then |avg (fun b => Real.cos (ρ k b * x))| else 0)
  have hf (x : ℝ) : f x ≤ 1 := by
    apply avg_one_bound
    intro k
    split
    · exact avg_cos_bound (ρ k) x
    · exact zero_le_one
  obtain ⟨w,hw⟩ := s_point ht he z f hf (fun x hx heq => hcos x _ hx hz heq)
  have h := s_combine hn hB mask (fun a => dot (ampT A (θ a).val) (ampT D (θ a).val))
    (fun a => sCap τ w (θ a))
    (fun k a b => Real.cos (ρ k b * inner ℝ (θ a).val z))
    (fun a => hbound A D hA hD (θ a)) (hcap w) (fun a => hw (θ a))
  exact h.trans_eq (mul_div_cancel₀ η (zero_lt_one.trans_le hb).ne')

end Peak
