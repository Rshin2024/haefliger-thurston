import Peak.AMass
import Peak.AEnergy

/-! Selection of one positive-mass cell controlling all prescribed energies. -/
noncomputable section
namespace Peak.A

/-- A bound on every weighted mean gives one positive-mass index at which
all the nonnegative costs are small. No positivity of the individual
weights or nonemptiness of the test set is required. -/
private theorem choose_cost {L G I : Type} [Fintype L] [Fintype I]
    (H : Finset G) (μ : L → ℝ) (X : L → G → I → ℝ) (D : G → ℝ)
    {m B : ℝ} (hμ : ∀ l, 0 ≤ μ l) (hm : m ≤ ∑ l, μ l)
    (hB : 0 ≤ B) (hcap : (∑ g ∈ H, ∑ _ : I, D g) < m * B)
    (hX : ∀ l g i, 0 ≤ X l g i)
    (hD : ∀ g ∈ H, ∀ i, (∑ l, μ l * X l g i) ≤ D g) :
    ∃ l, 0 < μ l ∧ ∀ g ∈ H, ∀ i, X l g i ≤ B := by
  let total (l : L) := ∑ g ∈ H, ∑ i, X l g i
  have upper : (∑ l, μ l * total l) ≤ ∑ g ∈ H, ∑ _ : I, D g := by
    simp only [total, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun g hg => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun i _ => hD g hg i
  have point (l : L) (g : G) (hg : g ∈ H) (i : I) : X l g i ≤ total l := by
    have hi : X l g i ≤ ∑ j, X l g j :=
      Finset.single_le_sum (fun j _ => hX l g j) (Finset.mem_univ i)
    exact hi.trans (Finset.single_le_sum
      (f := fun a => ∑ j, X l a j)
      (fun a _ => Finset.sum_nonneg fun j _ => hX l a j) hg)
  by_contra hnone
  have lower (l : L) : μ l * B ≤ μ l * total l := by
    rcases (hμ l).eq_or_lt with hz | hp
    · rw [← hz, zero_mul, zero_mul]
    apply mul_le_mul_of_nonneg_left _ hp.le
    exact (lt_of_not_ge fun hl => hnone ⟨l,hp,fun g hg i => (point l g hg i).trans hl⟩).le
  apply (not_le_of_gt hcap)
  calc
    m * B ≤ (∑ l, μ l) * B := mul_le_mul_of_nonneg_right hm hB
    _ = ∑ l, μ l * B := Finset.sum_mul ..
    _ ≤ ∑ l, μ l * total l := Finset.sum_le_sum fun l _ => lower l
    _ ≤ _ := upper

/-- The bound depends on the prescribed finite test and the two analytic
constants, and is chosen before either of the packet's finite index sets. -/
theorem select_energy {d : Shape} {m C : ℝ} (hm : 0 < m) (hc : 1 ≤ C)
    (H : Finset (Maps d)) (hH : ∀ g ∈ H, uniformD g) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {ι L : Type} [Fintype ι] [Fintype L] {P : Packet d ι L}
      {f A e}, TestOK f A e m C P →
      ∃ l : L, 0 < mass P l ∧ ∀ g ∈ H, ∀ i : Fin d.p, cost P l g i ≤ B := by
  let D (g : Maps d) := C * tdot (forms g) (forms g)
  let R := ∑ g ∈ H, ∑ _ : Fin d.p, D g
  let B := max 1 (R / m + 1)
  have hB : 1 ≤ B := le_max_left _ _
  have hcap : R < m * B := by
    rw [mul_comm]
    exact (div_lt_iff₀ hm).mp ((lt_add_one _).trans_le (le_max_right _ _))
  refine ⟨B, hB, ?_⟩
  intro ι L _ _ P f A e h
  exact choose_cost H (mass P) (cost P) D (mass_nonneg h) (mass_lower h)
    (zero_le_one.trans hB) hcap (cost_nonneg h)
    (fun g hg i => energy_bound h hc (hH g hg) i)

end Peak.A
