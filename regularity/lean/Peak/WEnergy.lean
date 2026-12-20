import Peak.WTransfer
import Peak.WFirst
import Peak.WSecond
import Peak.WPick
import Peak.WQuadratic

/-! # One-mask estimates and energy of the empirical packet -/
noncomputable section
namespace Peak.WSeq
open Filter MeasureTheory
open scoped Topology

variable {d : Shape} {x : E d} {r δ β a L μ : ℝ}
    (S : WSeq x r δ β a L) {ι : Type} [Fintype ι] {A : ι → Maps d}

theorem packet_first (ha : 0 < a) (W : Masks A S.N S.G μ)
    (hA : ∀ j, uniformD (A j)) {e : ι} (he : A e = 1)
    (i : Fin d.p) (l : W.L) (j : ι) (hc : j = e ∨ W.t l j < 1) :
    Asym (fun m => ∫ y, ‖(S.packet W).U i l j m y‖)
      (fun m => cost d a * (S.packet W).μ l m * W.t l j) := by
  have ht := Peak.W.asym_transfer (S.mean_first ha W he l j (hA j) hc)
    (S.first_close (A j)⁻¹ (hA j).inv (W.w l) (W.form l) (W.slow l))
  obtain ⟨C, -, hg⟩ := (hA j).inv
  intro ε hε
  filter_upwards [ht ε hε] with m hm
  exact (probe_first_le (S.data m) ha (hg m) (S.valid m) i (W.w l m)
    (r_slow_cont (W.slow l) m) (fun k _ => W.nonneg l m k)).trans hm

theorem packet_second (ha : 0 < a) (W : Masks A S.N S.G μ)
    (hA : ∀ j, uniformD (A j)) (i : Fin d.p) (l : W.L) (j : ι) :
    Asym (fun m => W.t l j ^ (d.p-2) * (S.packet W).D i l j m)
      (fun m => cost d a * (S.packet W).μ l m) := by
  refine Peak.W.asym_transfer (S.mean_second ha W i l j (hA j)) ?_
  have hp := (S.second_close (A j)⁻¹ (hA j).inv (W.w l) (W.form l)
    (W.slow l) i).const_mul (W.t l j ^ (d.p-2))
  rw [mul_zero] at hp
  exact hp.congr fun m => mul_sub _ _ _

end Peak.WSeq
