import Range.AExtendBound

/-! Extension of grid displacements by a geometrically summable family of layers. -/

noncomputable section
namespace HTRange.A
open FiniteTransport
open scoped ContDiff

variable {p n d B : ℕ} {g : Grid p n d B} {H : ℝ}

private lemma extend_rate (g : Grid p n d B) (C W : ℝ) (j : ℕ) :
    C * (W * (g.q / (B:ℝ)) ^ j) * ((g.q ^ (j+5))⁻¹) ^ (d+1) =
      C * W * (g.q⁻¹ ^ (d+1)) ^ 5 * (1/2 : ℝ)^j := by
  have hq := g.pos
  have hB : (B : ℝ) ≠ 0 := by
    intro e
    have h := g.rate
    rw [e, zero_mul] at h
    norm_num at h
  have hrate : g.q / (B:ℝ) * (g.q⁻¹ ^ (d+1)) = (1 / 2 : ℝ) := by
    calc
      _ = 1 / ((B:ℝ) * g.q^d) := by
        rw [pow_succ, inv_pow]
        field_simp
      _ = _ := by rw [g.rate]
  have he : ((g.q ^ (j+5))⁻¹) ^ (d+1) = (g.q⁻¹ ^ (d+1)) ^ (j+5) := by
    rw [← inv_pow, ← pow_mul, Nat.mul_comm (j+5) _, pow_mul]
  rw [he, pow_add, ← hrate, mul_pow]
  ring

/-- The order-(d+1) cost is summable because B times q to the d is two. -/
theorem extend_series (lay : ∀ k, Nonempty (Layer g H k)) (f : ℕ → Addr p → E n)
    (hf : ∀ j a b, Legal B a → Legal B b → Near B (j+1) a b → f j a = f j b)
    (hw : ∃ W : ℝ, ∀ j a, Legal B a → ‖f j a‖ ≤ W * (g.q / (B:ℝ))^j) :
    ∃ U : E n → E n, ContDiff ℝ (d+1) U ∧
      ∀ a, Legal B a → ∀ z ∈ g.slot a, U z = ∑' j, f j a := by
  obtain ⟨w,hw⟩ := hw
  obtain ⟨C,hC⟩ := Layer.profile_bound n (d+1)
  let W := max 0 w
  let L (j : ℕ) := Classical.choice (lay (j+1+3))
  let u (j : ℕ) := (L j).interp (f j)
  have hs (j : ℕ) : ContDiff ℝ (↑(d+1 : ℕ) : ℕ∞ω) (u j) :=
    (L j).interp_smooth (f j) _
  have hb (j : ℕ) : Critical.Pack.Size (d+1)
      (C * W * (g.q⁻¹ ^ (d+1)) ^ 5 * (1/2 : ℝ)^j) (u j) := by
    have hp : 0 ≤ (g.q / (B:ℝ)) ^ j :=
      pow_nonneg (div_nonneg g.pos.le (Nat.cast_nonneg _)) _
    rw [← extend_rate g C W j]
    exact (L j).interp_bound (f j) hC (mul_nonneg (le_max_left _ _) hp)
      (fun a ha => (hw j a ha).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp))
  refine ⟨Critical.Pack.series u, ?_, ?_⟩
  · have h := Critical.Pack.series_contDiff (q := (1/2 : ℝ)) (by norm_num) (by norm_num) hs hb
    simpa only [Nat.cast_succ] using h
  · intro a ha z hz
    exact tsum_congr fun j => (L j).interp_slot le_rfl (f j) (hf j) a ha z hz

end HTRange.A
