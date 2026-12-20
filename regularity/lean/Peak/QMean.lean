import Peak.QPulse
import Peak.QScale

/-! The mean square difference, with the cross terms written explicitly. -/
noncomputable section
namespace Peak.Q
open Metric MeasureTheory Filter
open scoped Topology
variable {d : Shape} {n : ℕ}


private lemma average_linear {J : Type} [Fintype J] (f h u : J → ℝ) :
    avg f - 2 * avg h + avg u = avg (fun j => f j - 2 * h j + u j) := by
  unfold avg
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    add_div, sub_div, mul_div_assoc]

lemma abs_average {J : Type} [Fintype J] [Nonempty J] (f : J → ℝ) {b : ℝ}
    (e : ∀ j, |f j| ≤ b) : |avg f| ≤ b := by
  have hc : 0 < (Fintype.card J : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [avg, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  calc
    |∑ j, f j| ≤ ∑ j, |f j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : J, b := Finset.sum_le_sum fun j _ => e j
    _ = b * (Fintype.card J : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

lemma avg_cap {B z M p : ℝ} (hn : 0 < n) (hB : 0 ≤ B) (hz : 0 ≤ z) (hm : 0 ≤ M)
    (f : Fin n → ℝ)
    (e : ∀ k : Fin n, |f k| ≤ M * (cost n B (band n k.val * z) + p)) :
    |avg f| ≤ M * (rate B n + p) := by
  let c := fun k : Fin n => cost n B (band n k.val * z)
  have hp : 0 < (Fintype.card (Fin n):ℝ) := by rw [Fintype.card_fin]; positivity
  calc
    _ ≤ avg (fun k => M * (c k + p)) := by
      unfold avg
      rw [abs_div,abs_of_pos hp]
      exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum (fun k _ => e k))) hp.le
    _ = M * (avg c + p) := by
      rw [avg, ← Finset.mul_sum, mul_div_assoc, Finset.sum_add_distrib, add_div,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hp.ne']
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left (cost_avg hB hz hn) p) hm

variable {Ω : Type} [Fintype Ω]

def defect (G : Grid d n) (u : Fin n → Ω → Tone d) (i : Fin d.p)
    (g h : D d) (W : Weight d) (y : E d) :=
  G.meanGram u i i g g W W y - 2 * G.meanGram u i i g h W W y +
    G.meanGram u i i h h W W y

def localDiff (G : Grid d n) (u : Fin n → Ω → Tone d) (i : Fin d.p)
    (g h : D d) (W : Weight d) (y : E d) (q : Cell d n) :=
  avg fun k => avg fun b => sqdiff (G.pulse q (u k b) i g W y) (G.pulse q (u k b) i h W y)

lemma expand (G : Grid d n) (u : Fin n → Ω → Tone d) (i : Fin d.p)
    (g h : D d) (W : Weight d) (y : E d) :
    defect G u i g h W y = ∑ q, localDiff G u i g h W y q := by
  unfold defect Grid.meanGram
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro q _
  rw [average_linear]
  simp_rw [average_linear]
  rfl

lemma local_zero {G : Grid d n} (u : Fin n → Ω → Tone d) (i : Fin d.p)
    (g h : D d) (W : Weight d) (y : E d) (q : Cell d n)
    (hg : G.bump q (g y) = 0) (hh : G.bump q (h y) = 0) :
    localDiff G u i g h W y q = 0 := by
  simp [localDiff,avg,sqdiff,Grid.pulse,hg,hh,dot]

end Peak.Q
