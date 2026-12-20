import FiniteCritical.Average
import FiniteCritical.AverageActor

/-!
The conditional drift is small in the genuine Sobolev norm. We first
prove this before right composition, component by component using (4),
(8), and (9), and retain constants independent of the finite actor list.
-/
noncomputable section

namespace Critical.Average
open FiniteOrderTools.Rapid
open MeasureTheory Set Equiv Metric Spectral
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {r : ℕ} {a b : ℝ} {f : Perm E} {g : E ≃ₜ E}

def volFactor : ℝ := Real.sqrt (μ.real (closedBall (0:E) (1/2)))

omit [FiniteDimensional ℝ E] [NormedSpace ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem volFactor_nonneg : 0 ≤ volFactor μ := Real.sqrt_nonneg _

theorem single_error (hr : 1 ≤ r) (hg : Good r b g) (hb : b ≤ 1/32)
    (hf : Small r (3/8) a f) (ha : a ≤ 1) (j : Index E r) :
    ‖jet μ (regular (conjugate_small hg hb hf ha)) j -
      halfDensity μ g hg.forward_one hg.inverse_one (jet μ (regular hf) j)‖ ≤
      volFactor μ * (Calculus.jacobianCost E r * b * a) := by
  let := FiniteDimensional.proper ℝ E
  let z := jet μ (regular hf) j
  let v := jet μ (regular (conjugate_small hg hb hf ha)) j
  let w := halfDensity μ g hg.forward_one hg.inverse_one z
  let q := fun x => coord j (offset (conjugate g f)) x -
    Real.sqrt |(fderiv ℝ (g.symm : E → E) x).det| * coord j (offset f) (g.symm x)
  have hz : (z : E → ℝ) =ᵐ[μ] coord j (offset f) := jet_spec μ (regular hf) j
  have hv : (v : E → ℝ) =ᵐ[μ] coord j (offset (conjugate g f)) :=
    jet_spec μ (regular (conjugate_small hg hb hf ha)) j
  have he : ((v-w : Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ] q := by
    filter_upwards [Lp.coeFn_sub v w, hv,
      halfDensity_spec μ g hg.forward_one hg.inverse_one hz] with x hx hxv hxw
    change w x = _ at hxw
    rw [hx, Pi.sub_apply, hxv, hxw]
  have ho : ∀ x ∉ closedBall (0:E) (1/2), q x = 0 := by
    intro x hx
    have hu : g.symm x ∉ closedBall (0:E) (3/8) := by
      rw [mem_closedBall_zero_iff] at hx ⊢
      intro h
      have hnorm := norm_le_norm_sub_add x (g.symm x)
      rw [norm_sub_rev] at hnorm
      linarith [hg.inverse_moves x]
    unfold q
    rw [coord_off j isClosed_closedBall (offset_off (conjugate_supp hg hb hf.supp)) x hx,
      coord_off j isClosed_closedBall (offset_off hf.supp) (g.symm x) hu, mul_zero, sub_zero]
  have hn := hf.nonneg
  have hn' : 0 ≤ b := by linarith [Calculus.size_nonneg hg.forward_size]
  have hj : 0 ≤ Calculus.jacobianCost E r := zero_le_one.trans (Calculus.jacobianCost_ge _ _)
  exact norm_of_supported (isCompact_closedBall _ _) he ho
    (by positivity) (near_error hr hg hb hf ha j)

theorem local_input (hf : Small r (3/8) a f) (j : Index E r) :
    LocalInput (jet μ (regular hf) j) := by
  filter_upwards [jet_spec μ (regular hf) j] with x hx
  intro ho
  exact hx.trans (coord_off j isClosed_closedBall (offset_off hf.supp) x
    (fun hi => ho (closedBall_subset_closedBall (by norm_num : (3:ℝ)/8 ≤ 2) hi)))

/-- The scalar coefficient only involves dimension, measure, and jet order. -/
def driftFactor (r : ℕ) : ℝ :=
  volFactor μ * (Calculus.jacobianCost E r + 1) + 2

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem driftFactor_pos (r : ℕ) : 0 < driftFactor μ r := by
  have := volFactor_nonneg μ
  have hj : 0 ≤ Calculus.jacobianCost E r := zero_le_one.trans (Calculus.jacobianCost_ge _ _)
  unfold driftFactor
  positivity

def driftCost (r : ℕ) := count E r * driftFactor μ r

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem driftCost_nonneg (r : ℕ) : 0 ≤ driftCost μ r :=
  mul_nonneg (count_nonneg _ _) (driftFactor_pos _ _).le


theorem mean_bound (hr : 1 ≤ r) (hb' : 0 < b) (hb : b ≤ 1/32)
    (p : Distribution (E ≃ₜ E)) (hg : ∀ i, Good r b (p.actor i))
    {R K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (hap : LocalAverage μ p hg R K)
    (hR : ‖R‖ ≤ b) (hK : HasFiniteRank K) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      ∀ (a : ℝ) (f : Perm E) (hf : Small r (3/8) a f) (ha : a ≤ 1),
      Size (offset f) (r-1) (η*a) →
      ‖∑ i, p.w i • jet μ (regular (conjugate_small (hg i) hb hf ha))‖ ≤
        driftCost μ r * b * a := by
  let := FiniteDimensional.proper ℝ E
  let S := closedBall (0:E) (1/2)
  have hs : IsCompact S := isCompact_closedBall _ _
  obtain ⟨C, hC, hweak⟩ := finite_rank_control hs hK hb'
  let η := min 1 (b/(C+1))
  have hη : 0 < η := by unfold η; positivity
  have he : C*η ≤ b := by
    calc
      _ ≤ (C+1)*η := mul_le_mul_of_nonneg_right (by linarith) hη.le
      _ ≤ (C+1)*(b/(C+1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = _ := mul_div_cancel₀ _ (by positivity)
  refine ⟨η, hη, min_le_left _ _, ?_⟩
  intro a f hf ha hlo
  have hn := hf.nonneg
  have hd := driftFactor_pos μ r
  have hv (i) := regular (conjugate_small (hg i) hb hf ha)
  rw [driftCost, mul_assoc, mul_assoc]
  refine norm_space_le μ (by positivity) ?_
  intro j
  let z := jet μ (regular hf) j
  have ho : ∀ x ∉ S, offset f x = 0 :=
    offset_off (hf.supp.mono (closedBall_subset_closedBall (by norm_num)))
  have hj : Component S a (η*a) z :=
    jet_component μ (regular hf) hr hs.isClosed ho hf.size hlo j
  have hz : ‖z‖ ≤ volFactor μ * a := hj.norm_le hs hn
  have hRz : ‖R z‖ ≤ b * (volFactor μ * a) :=
    (R.le_opNorm z).trans (mul_le_mul hR hz (norm_nonneg _) hb'.le)
  have hKz : ‖K z‖ ≤ b*a + b*a := by
    refine (hweak a (η*a) hn (by positivity) z hj).trans ?_
    rw [← mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_right he hn) _
  let v := fun i => jet μ (hv i) j
  let y := fun i => halfDensity μ (p.actor i) (hg i).forward_one (hg i).inverse_one z
  have heq : ∑ i, p.w i • y i = R z + K z := hap z (local_input μ hf j)
  have hdiff : ‖∑ i, p.w i • (v i - y i)‖ ≤
      volFactor μ * (Calculus.jacobianCost E r * b * a) :=
    norm_mean_le p.w p.nonneg p.mass (fun i => v i-y i)
      (fun i => single_error μ hr (hg i) hb hf ha j)
  simp_rw [smul_sub] at hdiff
  rw [Finset.sum_sub_distrib, heq] at hdiff
  have hproj : (∑ i, p.w i • jet μ (hv i) : Space μ r) j = ∑ i, p.w i • v i := by
    let L : Space μ r →L[ℝ] Lp ℝ 2 μ := PiLp.proj 2 _ j
    change L (∑ i, p.w i • jet μ (hv i)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul L _ _
  rw [hproj]
  exact (norm_le_norm_sub_add _ (R z + K z)).trans
    ((add_le_add hdiff ((norm_add_le _ _).trans (add_le_add hRz hKz))).trans
      (le_of_eq (by unfold driftFactor; ring)))

end Critical.Average
