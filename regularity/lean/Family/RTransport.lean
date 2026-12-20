import Family.RWeight
import Family.RChange
import Family.RMass
import Family.RLowerInt
import Family.CSignal
import Family.WRInterface

/-! Change variables in the leading term of a logarithmic Jacobian derivative.
The difference from the untransported test splits into curl terms, each
controlled by the transformed volume of its own cell. -/
noncomputable section
namespace HTFamily

open Filter MeasureTheory
open scoped Topology ContDiff

variable {d : ℕ} [NeZero d]

def rCell (g a h : D d) (v : Scalar d) (t : Tone d) (i : Fin 2) (c : Scalar d)
    (u : CurlIndex d) : Scalar d :=
  rPiece g (a*h⁻¹) t i (rWeight v a h t.θ u) (fun y => c ((a*h⁻¹) y)) u

private theorem r_cell_expand {a h : Maps d} (ha : uniformD a) (hh : uniformD h)
    (n : ℕ) (g : D d) (v : Scalar d) (t : Tone d) (ht : ‖t.θ‖ = 1)
    (i : Fin 2) (c : Scalar d) (y : E d) :
    v y * c (((a*h⁻¹) n) y) * t.eval i (((a*h⁻¹) n) y) *
      (dot (form g y) (power (rT (a n) (h n) t.θ y)) -
       dot (form g y) (power (rR ((a*h⁻¹) n) t.θ y))) =
      ∑ u, rCell g (a n) (h n) v t i c u y := by
  rw [r_tel _ _ _ _ (r_inner_T ha hh n ht y) (r_inner_R (ha.mul hh.inv) n ht y)]
  simp only [CurlIndex, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun k _ => ?_
  simp only [rCell, rPiece, rWeight, Pi.mul_apply, Pi.inv_apply]
  ring

private theorem r_change_expand {N : ℕ → ℕ} {G : ∀ n, Grid d (N n)}
    {z : ∀ n, Cell d (N n) → Tone d} {m : ℝ}
    {a g h : Maps d} {w : Weight d}
    (ha : uniformD a) (hw : lip w) (hg : uniformD g) (hh : uniformD h)
    (i : Fin 2) (hu : good (batchT N G z i a))
    (hv : good (batchT N G z i (a*h⁻¹)))
    (n : ℕ) (hamp : (G n).amp = m) (ht : ∀ j, Valid (N n) (z n j)) :
    test (fun k => rLead (g k) (h k)) (batchT N G z i a) w n -
      observe g (batchT N G z i (a*h⁻¹)) (shift h w) n =
    ∫ y, ∑ j, ∑ u, rCell (g n) (a n) (h n)
      (fun x => w n ((h n)⁻¹ x) * jac ((a*h⁻¹) n) x * m) (z n j) i ((G n).bump j) u y := by
  have hl := r_lead_integrable hg hh hw hu n
  have hs : lip (shift h w) := hw.comp hh.inv
  have hr := r_test_integrable hs hv n (hg.good.1 n)
  obtain ⟨_, _, ca⟩ := show uniformD a from ha
  obtain ⟨_, _, cg⟩ := show uniformD g from hg
  obtain ⟨_, _, ch⟩ := show uniformD h from hh
  refine (r_change (G n) (z n) i (w := w n) (cg n) (ch n) (ca n) hl hr).trans ?_
  apply integral_congr_ae
  filter_upwards with y
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← r_cell_expand ha hh n (g n)
    (fun x => w n ((h n)⁻¹ x) * jac ((a*h⁻¹) n) x * m)
    (z n j) (ht j).unit i ((G n).bump j) y, hamp]
  simp only [Pi.mul_apply, Pi.inv_apply]
  ring

theorem r_transport {N : ℕ → ℕ} {G : ∀ n, Grid d (N n)}
    {z : ∀ n, Cell d (N n) → Tone d}
    {x : E d} {r β m L : ℝ} (hL : 1 ≤ L)
    (hN : Tendsto N atTop atTop) (hG : ∀ n, GridData x r β m L (G n))
    (ht : ∀ n j, Valid (N n) (z n j)) (i : Fin 2)
    {a g h : Maps d} {w : Weight d}
    (ha : uniformD a) (hw : lip w) (hg : uniformD g) (hh : uniformD h)
    (hu : good (batchT N G z i a)) (hv : good (batchT N G z i (a*h⁻¹))) :
    Tendsto (fun n => test (fun k => rLead (g k) (h k)) (batchT N G z i a) w n -
      observe g (batchT N G z i (a*h⁻¹)) (shift h w) n) atTop (𝓝 0) := by
  let b := a * h⁻¹
  let v : Weight d := fun n y => w n ((h n)⁻¹ y) * jac (b n) y * m
  let f := fun n (j : Cell d (N n)) =>
    rCell (g n) (a n) (h n) (v n) (z n j) i ((G n).bump j)
  suffices Tendsto (fun n => ∫ y, ∑ j, ∑ u, f n j u y) atTop (𝓝 0) from
    this.congr (fun n => (r_change_expand ha hw hg hh i hu hv n (hG n).amp (ht n)).symm)
  have hb : uniformD b := ha.mul hh.inv
  obtain ⟨C, hC, hc, hcS, hcA, hcD, hmass⟩ := grid_comp_mass hb hL hG
  obtain ⟨B, hB, hwm⟩ := r_weight_bound (r_shift_lip m hw ha hh) ha hh
  obtain ⟨M, hM, hgM, _⟩ := hg.good.2
  obtain ⟨_, _, cb⟩ := hb
  obtain ⟨_, _, cg⟩ := hg
  have hM0 := zero_le_one.trans hM
  have hC0 := zero_le_one.trans hC
  refine r_aggregate hN (M := 4 * (((2*d : ℕ) : ℝ)*M) * B * C)
    (by positivity) hmass f ?_
  intro n j u
  have hb1 : ContDiff ℝ 1 (b n : E d → E d) :=
    (cb n).1.regular.of_le (by simp)
  obtain ⟨hw₀, hw₁⟩ := hwm n _ (ht n j).unit u
  exact r_piece_bound i u (cg n) hb1 hM0 hB hC0 (hgM n) (ht n j)
    hw₀ hw₁ (hc n j) (hcS n j) (hcA n j) (hcD n j)

end HTFamily
