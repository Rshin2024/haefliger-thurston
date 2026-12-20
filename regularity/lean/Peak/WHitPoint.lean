import Peak.WHitPower
import Peak.WAvgs
import Peak.WObs
import Peak.WSInterface
import Peak.FTotal

/-! The identity probe tests one color exactly, with the mask evaluated
in the band of the sampled tone. -/
noncomputable section
namespace Peak
open W
variable {d : Shape} {n : ℕ} {x : E d} {r β a L C η : ℝ} {G : Grid d n}
    {Ω : Type} [Fintype Ω] {u : Fin n → Ω → Tone d}

private lemma hit_pulse (G : Grid d n) (q : Cell d n) (t : Tone d)
    (ht : ‖t.θ‖ = 1) (j i : Fin d.p) (W : Weight d) (y : E d) :
    dot (G.pulse q t j 1 1 y) (G.pulse q t i 1 W y) =
      G.amp^2 * (G.bump q y)^2 * W t.band y * (t.eval j y * t.eval i y) := by
  have hf : fderiv ℝ ((1 : D d) : E d → E d) y = ContinuousLinearMap.id ℝ (E d) :=
    fderiv_id
  let v := ampT (ContinuousLinearMap.id ℝ (E d)) t.θ
  have hv : dot v v = 1 := dot_ampT_id ht
  calc
    _ = G.amp^2 * (G.bump q y)^2 * W t.band y * (t.eval j y * t.eval i y) * dot v v := by
      simp only [dot, Grid.pulse, hf, Equiv.Perm.one_apply, Pi.one_apply, v, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [hv, mul_one]

private lemma hit_eval (hu : ToneLaw n C η u) (k : Fin n) (j i : Fin d.p) (y : E d) :
    avg (fun b => (u k b).eval j y * (u k b).eval i y) =
      if i = j then (2*(d.p:ℝ))⁻¹ else 0 := by
  by_cases he : i = j
  · subst i
    simpa [sq] using hu.energy k j y
  · have hz (b : Ω) : (u k b).eval j y * (u k b).eval i y = 0 := by
      by_cases hj : j = (u k b).color
      · have hi : i ≠ (u k b).color := fun h => he (h.trans hj.symm)
        simp [Tone.eval, hi]
      · simp [Tone.eval, hj]
    simp only [hz, avg_zero, ite_eq_right he]

private lemma hit_cell (G : Grid d n) (hu : ToneLaw n C η u) (q : Cell d n)
    (j i : Fin d.p) (W : Weight d) (y : E d) (k : Fin n) :
    avg (fun b => dot (G.pulse q (u k b) j 1 1 y) (G.pulse q (u k b) i 1 W y)) =
      if i = j then G.amp^2 * (G.bump q y)^2 * W k.val y / (2*(d.p:ℝ)) else 0 := by
  have he (b : Ω) := hit_pulse G q (u k b) (hu.valid k b).unit j i W y
  simp only [he, hu.idx, avg_scale, hit_eval hu]
  split <;> simp [div_eq_mul_inv]

lemma GridData.total_sq (hG : GridData x r β a L G) (y : E d) :
    ∑ q, (G.bump q y)^2 = (G.total y)^2 := by
  calc
    _ = ∑ q, G.bump q y * G.total y := by
      apply Finset.sum_congr rfl
      intro q _
      by_cases hz : G.bump q y = 0
      · simp [hz]
      · rw [hG.total_eq_of_mem q y (subset_tsupport _ hz), sq]
    _ = _ := by rw [← Finset.sum_mul, sq]; rfl

theorem GridData.meanGram_id_point (hG : GridData x r β a L G)
    (hu : ToneLaw n C η u) (j i : Fin d.p) (W : Weight d) (y : E d) :
    G.meanGram u j i 1 1 1 W y =
      if i = j then avg (fun k : Fin n =>
        G.amp^2 * (G.total y)^2 * W k.val y / (2*(d.p:ℝ))) else 0 := by
  simp only [Grid.meanGram, hit_cell G hu]
  by_cases he : i = j
  · simp only [ite_eq_left he]
    rw [← avg_sum (fun (k : Fin n) q => G.amp^2 * (G.bump q y)^2 * W k.val y / (2*(d.p:ℝ)))]
    apply avg_congr
    intro k
    rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum, hG.total_sq]
  · simp [he, avg_zero]

end Peak
