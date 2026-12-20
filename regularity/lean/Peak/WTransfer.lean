import Peak.WPacket
import Peak.ADot

/-! # Transferring the deterministic estimates to the empirical packets -/
noncomputable section
namespace Peak.W
open Filter MeasureTheory
open scoped Topology

variable {d : Shape} {U V : Probe d}

theorem test_sub (hu : good U) (hv : good V) (m : ℕ) :
    test (U-V) (U-V) 1 m = test U U 1 m - 2 * test U V 1 m + test V V 1 m := by
  rw [A.test_sum (hu.sub hv) (hu.sub hv), A.test_sum hu hu, A.test_sum hu hv,
    A.test_sum hv hv, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hu' := hu.comp j
  have hv' := hv.comp j
  have h₁ := A.prod_integrable hu' hu' m
  have h₂ := A.prod_integrable hu' hv' m
  have h₃ := A.prod_integrable hv' hv' m
  have hl : Integrable (fun x => A.comp U j m x * A.comp U j m x -
      2 * (A.comp U j m x * A.comp V j m x)) := h₁.sub (h₂.const_mul 2)
  rw [← integral_const_mul, ← integral_sub h₁ (h₂.const_mul 2),
    ← integral_add hl h₃]
  apply integral_congr_ae
  filter_upwards with y
  simp only [A.comp,Pi.sub_apply]
  ring

theorem asym_transfer {u v w : ℕ → ℝ} (hu : Asym v w)
    (hv : Tendsto (fun m => u m - v m) atTop (𝓝 0)) : Asym u w := by
  intro ε he
  filter_upwards [hu (ε/2) (half_pos he), hv.eventually (gt_mem_nhds (half_pos he))]
    with m hm hn
  change u m - v m < ε/2 at hn
  linarith only [hm,hn]

theorem tendsto_gram {u v : ℕ → ℝ}
    (h : Tendsto (fun m => u m - v m) atTop (𝓝 0))
    (hv : Tendsto v atTop (𝓝 0)) : Tendsto u atTop (𝓝 0) := by
  simpa only [sub_add_cancel,add_zero] using (h.add hv)

theorem tendsto_tie {u v w a b c : ℕ → ℝ}
    (hu : Tendsto (fun m => u m - a m) atTop (𝓝 0))
    (hv : Tendsto (fun m => v m - b m) atTop (𝓝 0))
    (hw : Tendsto (fun m => w m - c m) atTop (𝓝 0))
    (hd : Tendsto (fun m => a m - 2*b m + c m) atTop (𝓝 0)) :
    Tendsto (fun m => u m - 2*v m + w m) atTop (𝓝 0) := by
  have h := ((hu.sub (hv.const_mul 2)).add hw).add hd
  simp only [mul_zero,sub_zero,add_zero] at h
  refine h.congr fun m => ?_
  ring

theorem test_batch {N : ℕ → ℕ} (G : ∀ m, Grid d (N m)) (z : ∀ m, Cell d (N m) → Tone d)
    (W V : ℕ → Weight d) (i j : Fin d.p) (g h : Maps d) (m : ℕ) :
    test (batchP N G z W i g) (batchP N G z V j h) 1 m =
      (G m).gram (z m) i j (g m) (h m) (W m) (V m) := by
  simp only [test,Pi.one_apply,one_mul,batchP,Grid.gram]

end Peak.W
