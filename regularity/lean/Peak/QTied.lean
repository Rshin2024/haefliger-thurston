import Peak.QSum
import Peak.QPay
import Peak.FPulse
import Peak.WIntegrals

/-! Mean squares for labels assigned to a common representative. -/
noncomputable section
namespace Peak.Q
open Metric MeasureTheory Filter
open scoped Topology
variable {d : Shape} {n : ℕ}


variable {x : E d} {r β a L : ℝ}
  {N : ℕ → ℕ} {G : ∀ m, Grid d (N m)}
  {Ω : ℕ → Type} [∀ m, Fintype (Ω m)] [∀ m, Nonempty (Ω m)]
  {u : ∀ m, Fin (N m) → Ω m → Tone d} {K η : ℕ → ℝ}
  {ι : Type} [Fintype ι] {A : ι → Maps d} {μ : ℝ}

lemma defect_limit (hG : ∀ m, GridData x r β a L (G m))
    (ha : 0 < a) (hL : 1 ≤ L) (hN : Tendsto N atTop atTop)
    (hu : ∀ m, ToneLaw (N m) (K m) (η m) (u m))
    (hA : ∀ j, uniformD (A j)) (P : Masks A N G μ)
    (i : Fin d.p) (l : P.L) (s t : ι) (e : P.rep l s = P.rep l t) :
    Tendsto (fun m => ∫ y, defect (G m) (u m) i (A s m)⁻¹ (A t m)⁻¹ (P.w l m) y)
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hctrl⟩ := pair_ctrl (hA s) (hA t)
  obtain ⟨M,hm,hb⟩ := one_estimates d C a L hC ha hL
  let B := 4 * (C+1)
  have hB : 0 ≤ B := by unfold B; linarith
  let V := volume.real (closedBall (0 : E d) (max C (‖x‖+r)))
  have hv : 0 ≤ V := measureReal_nonneg
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (4*M*(V+1))
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨τ,hτ,hd⟩ := derivative_small (d := d) C δ hC hδ
  filter_upwards [hN.eventually (eventually_gt_atTop 0),
    hN.eventually (scale hB hτ), ((rate_zero B).comp hN).eventually (ge_mem_nhds hδ),
    slow_unit (P.slow l)] with m hn ht hrate hslow
  obtain ⟨hs,hu'⟩ := hctrl m
  have H := close_of_rep P l s t e hn hs hu'
  have hpt := defect_est (hG m) hs.inv hu'.inv hb hm.le ((P.slow l).bound m)
    hslow H ht hn hB (hu m) i
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt (compact_integral hs.inv hu'.inv _ (by positivity : 0 ≤ 2*M)
    (defect_off (u := u m) (hG m) hs.inv hu'.inv (P.w l m) i) hpt) ?_
  have hr : rate B (N m) ≤ δ := hrate
  calc
    _ ≤ 2*M*(V*δ + δ) := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hr hv) (hd _ _ hs.inv hu'.inv)) (by positivity)
    _ = ε/2 := by
      have : 0 < V+1 := by positivity
      unfold δ
      field_simp
      ring
    _ < ε := half_lt_self hε

theorem tied (d : Shape) : Tied d := by
  intro N G x r β a L Ω _ _ u K η hG ha hL hN hu ι _ A μ hA P i l s t e
  refine (defect_limit hG ha hL hN hu hA P i l s t e).congr
    (fun m => ?_)
  obtain ⟨C,_,hctrl⟩ := pair_ctrl (hA s) (hA t)
  obtain ⟨hs,ht⟩ := hctrl m
  have w := slow_cts (P.slow l) m
  have aa := (hG m).meanGram_integrable (hu m) hs.inv hs.inv w w i i
  have ab := (hG m).meanGram_integrable (hu m) hs.inv ht.inv w w i i
  have bb := (hG m).meanGram_integrable (hu m) ht.inv ht.inv w w i i
  unfold defect
  refine (integral_add (aa.sub (ab.const_mul 2)) bb).trans ?_
  refine congrArg (· + _) ?_
  refine (integral_sub aa (ab.const_mul 2)).trans ?_
  rw [integral_const_mul]

#print axioms tied

end Peak.Q
