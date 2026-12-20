import Orbit.AFlatDefs
import Orbit.CLogOuter
import Orbit.CJet
import FiniteCritical.CalculusJacobian

/-! Uniform decay of the top logarithmic Jacobian tensor on a small sequence. -/

noncomputable section
namespace HTOrbit

open Filter Critical.Calculus
open scoped ContDiff Topology

variable {d : Shape}

/-- Every term of the positive-order composition has at least one
derivative of the Jacobian matrix, hence a factor bounded by ε. -/
private theorem form_tail_bound {f : D d} {ε M : ℝ}
    (hs : Critical.Small (d.d+1) 1 ε f)
    (he : ε ≤ 1) (hd : detCost (E d) * ε ≤ 1 / 2) (hM : 1 ≤ M)
    (hb : ∀ A : Matrix d, ‖A‖ ≤ 2 → 1 / 2 ≤ A.det →
      ∀ j : ℕ, j ≤ d.d → ‖iteratedFDeriv ℝ j logDet A‖ ≤ M) (x : E d) :
    ‖form f x‖ ≤ ∑ _ : OrderedFinpartition d.d, M * ε := by
  let J := fderiv ℝ (f : E d → E d)
  have hJ : ContDiff ℝ d.d J := hs.regular.fderiv_right (by simp)
  have hnear : ‖J x - ContinuousLinearMap.id ℝ (E d)‖ ≤ ε := by
    have h := hs.size x 1 (Nat.succ_le_succ (Nat.zero_le d.d))
    rwa [norm_iteratedFDeriv_one,
      fderiv_sub (hs.regular.differentiable (by simp) x) differentiableAt_id, fderiv_id] at h
  have hlower : 1 / 2 ≤ (J x).det := by
    have h := (det_dist _ hnear he).trans hd
    linarith [(abs_le.mp h).1]
  have hnorm : ‖J x‖ ≤ 2 := by
    have h := positive_jet hs.regular (hs.size x) 1 le_rfl
      (Nat.succ_le_succ (Nat.zero_le d.d))
    rw [norm_iteratedFDeriv_one, pow_one] at h
    exact h.trans (by linarith)
  have hout := logDet_regular ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hlower)
  have hcomp : ‖iteratedFDeriv ℝ d.d (logDet ∘ J) x‖ ≤
      ∑ _ : OrderedFinpartition d.d, M * ε := by
    rw [iteratedFDeriv_comp hout (hJ.contDiffAt (x := x))
      (show (d.d : ℕ∞ω) ≤ d.d by rfl), FormalMultilinearSeries.taylorComp]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro c _
    refine (c.norm_compAlongOrderedFinpartition_le _ _).trans ?_
    refine mul_le_mul (hb _ hnorm hlower c.length c.length_le) ?_
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (zero_le_one.trans hM)
    refine le_trans (b := ∏ _ : Fin c.length, ε)
      (Finset.prod_le_prod (fun _ _ => norm_nonneg _) ?_) ?_
    · intro i _
      exact small_deriv_jet hs x (c.partSize i) (c.partSize_pos i) (c.partSize_le i)
    · simpa using pow_le_of_le_one hs.nonneg he (c.length_pos d.hd).ne'
  refine le_trans ?_ hcomp
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro a
  change ‖iteratedFDeriv ℝ d.d (logDet ∘ J) x (fun j => basis (a j))‖ ≤ _
  simpa [basis] using (iteratedFDeriv ℝ d.d (logDet ∘ J) x).le_opNorm
    (fun j => basis (a j))

theorem forms_small {g : Maps d} {ε : ℕ → ℝ}
    (hs : ∀ n, Critical.Small (d.d+1) 1 (ε n) (g n))
    (he : Tendsto ε atTop (𝓝 0)) : err (forms g) := by
  obtain ⟨M, hM, hb⟩ := logDet_bound d (1 / 2) 2 (by norm_num)
  have hdet : Tendsto (fun n => detCost (E d) * ε n) atTop (𝓝 0) := by
    simpa using he.const_mul (detCost (E d))
  have htail : Tendsto (fun n => ∑ _ : OrderedFinpartition d.d, M * ε n)
      atTop (𝓝 0) := by
    simpa [nsmul_eq_mul] using
      (he.const_mul M).const_mul (Fintype.card (OrderedFinpartition d.d) : ℝ)
  intro δ hδ
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one),
    hdet.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    htail.eventually (gt_mem_nhds hδ)] with n hn hd ht
  exact fun x => (form_tail_bound (hs n) hn.le hd.le hM hb x).trans ht.le

/-- A whole finite tuple of tails is small at the same stage, even when
the individual displacement bounds have different rates. -/
theorem forms_small_columns {ι : Type} [Finite ι]
    {g : ι → Maps d} {ε : ι → ℕ → ℝ}
    (hs : ∀ i n, Critical.Small (d.d+1) 1 (ε i n) (g i n))
    (he : ∀ i, Tendsto (ε i) atTop (𝓝 0)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ i x, ‖forms (g i) n x‖ ≤ δ :=
  eventually_all.mpr fun i => forms_small (hs i) (he i) δ hδ

end HTOrbit
