import Peak.WObs
import Peak.WGridInterface
import Peak.WHitPower
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The disjoint cells reduce the squared norm of a sum of probes
to a single weighted scalar Cauchy inequality. -/

noncomputable section
namespace Peak.Major
variable {d : Shape} {n : ℕ} {G : Grid d n} {z : Cell d n → Tone d}
  {x : E d} {r β a L : ℝ} {ι : Type} [Fintype ι]

lemma active_cell (hG : GridData x r β a L G) (y : E d) :
    ∃ q : Cell d n, ∀ j, j ≠ q → G.bump j y = 0 := by
  by_cases h : ∃ q, G.bump q y ≠ 0
  · obtain ⟨q,hq⟩ := h
    refine ⟨q, ?_⟩
    intro j hj
    by_contra hn
    exact Set.disjoint_left.mp (hG.sep hj) (subset_tsupport _ hn) (subset_tsupport _ hq)
  · push Not at h
    exact ⟨fun _ => ⟨0, by positivity⟩, fun j _ => h j⟩

def factor (G : Grid d n) (q : Cell d n) (t : Tone d) (i : Fin d.p)
    (g : D d) (y : E d) : ℝ :=
  G.amp * G.bump q (g y) * jac g y * t.eval i (g y)

def direction (g : D d) (y : E d) (t : Tone d) : E d :=
  dual (trans (fderiv ℝ (g : E d → E d) y) t.θ)

lemma probe_cell (G : Grid d n) (z : Cell d n → Tone d) (i : Fin d.p) (g : D d)
    (y : E d) {q : Cell d n} (hq : ∀ j, j ≠ q → G.bump j (g y) = 0) (W : Weight d) :
    G.probe z i g W y =
      W (z q).band (g y) • (factor G q (z q) i g y • power (direction g y (z q))) := by
  funext l
  rw [Grid.probe, Finset.sum_eq_single q]
  · simp only [Pi.smul_apply, smul_eq_mul, factor, direction]
    ring
  · intro j _ hj
    simp [hq _ hj]
  · simp

lemma second_cell (G : Grid d n) (z : Cell d n → Tone d) (i : Fin d.p) (g : D d)
    (y : E d) {q : Cell d n} (hq : ∀ j, j ≠ q → G.bump j (g y) = 0) (W : Weight d) :
    (∑ j, G.secondCell j (z j) i g W y) =
      W (z q).band (g y) * ((factor G q (z q) i g y)^2 *
        ‖direction g y (z q)‖^(2*d.d)) := by
  rw [Finset.sum_eq_single q]
  · unfold Grid.secondCell factor direction
    ring
  · intro j _ hj
    simp [Grid.secondCell, hq _ hj]
  · simp

private lemma weighted_sq (c w : ι → ℝ) (hw : ∀ l, 0 ≤ w l) (hs : ∑ l, w l ≤ 1) :
    (∑ l, c l * w l)^2 ≤ ∑ l, c l^2 * w l := by
  have hn (l : ι) : 0 ≤ c l^2 * w l := mul_nonneg (sq_nonneg _) (hw l)
  have hh := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun l => c l * w l) (f := fun l => c l^2 * w l) (g := w)
    (fun l _ => hn l) (fun l _ => hw l) (fun l _ => le_of_eq (by ring))
  exact hh.trans (mul_le_of_le_one_right (Finset.sum_nonneg (fun l _ => hn l)) hs)

private lemma dot_scale (t : ℝ) (U : Tensor d) :
    dot (t • U) (t • U) = t^2 * dot U U := by
  simp only [dot, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

private lemma ray_bound (c w : ι → ℝ) (hw : ∀ l, 0 ≤ w l) (hs : ∑ l, w l ≤ 1)
    (t : ℝ) (v : E d) :
    dot (∑ l, c l • (w l • (t • power v))) (∑ l, c l • (w l • (t • power v))) ≤
      ∑ l, c l ^ 2 * (w l * (t^2 * ‖v‖^(2*d.d))) := by
  have he : (∑ l, c l • (w l • (t • power v))) =
      (∑ l, c l * w l) • (t • power v) := by
    rw [Finset.sum_smul]
    exact Finset.sum_congr rfl fun l _ => (mul_smul _ _ _).symm
  rw [he, dot_scale, dot_scale, s_dot_power]
  apply (mul_le_mul_of_nonneg_right (weighted_sq c w hw hs) (by positivity :
    0 ≤ t^2 * ‖v‖^(2*d.d))).trans
  rw [Finset.sum_mul]
  exact le_of_eq (Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _)

lemma quadratic (hG : GridData x r β a L G) (hz : ∀ q, Valid n (z q)) (i : Fin d.p)
    (g : D d) (W : ι → Weight d) (hw : ∀ l k, k < n → ∀ y, 0 ≤ W l k y)
    (hs : ∀ k, k < n → ∀ y, (∑ l, W l k y) ≤ 1) (c : ι → ℝ) (y : E d) :
    dot (∑ l, c l • G.probe z i g (W l) y) (∑ l, c l • G.probe z i g (W l) y) ≤
      ∑ l, c l ^ 2 * ∑ q, G.secondCell q (z q) i g (W l) y := by
  obtain ⟨q,hq⟩ := active_cell hG (g y)
  simp only [probe_cell G z i g y hq, second_cell G z i g y hq]
  exact ray_bound c (fun l => W l (z q).band (g y))
    (fun l => hw l _ (hz q).idx _) (hs _ (hz q).idx _) _ _

end Peak.Major
