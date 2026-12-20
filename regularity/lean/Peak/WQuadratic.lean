import Peak.WMajor
import Peak.WPacket

/-! The diagonal quadratic bound for the probes of a selected packet. -/
noncomputable section
namespace Peak.WSeq

variable {d : Shape} {x : E d} {r δ β a L μ : ℝ}
  {ι : Type} [Fintype ι] {A : ι → Maps d}

theorem packet_quadratic (S : WSeq x r δ β a L) (ha : 0 < a)
    (W : Masks A S.N S.G μ) (hA : ∀ j, uniformD (A j))
    (i : Fin d.p) (j : ι) (c : W.L → ℝ) (m : ℕ) :
    test (∑ l, c l • (S.packet W).U i l j) (∑ l, c l • (S.packet W).U i l j) 1 m ≤
      ∑ l, c l ^ 2 * (S.packet W).D i l j m := by
  obtain ⟨_, _, hc⟩ := hA j
  simp only [test, Pi.one_apply, one_mul, Finset.sum_apply, Pi.smul_apply]
  exact probe_quadratic_le (S.data m) ha (hc m).inv (S.valid m) i
    (fun l => W.w l m) (fun l => r_slow_cont (W.slow l) m)
    (fun l k _ => W.nonneg l m k) (fun k _ => W.sum m k) c

end Peak.WSeq
