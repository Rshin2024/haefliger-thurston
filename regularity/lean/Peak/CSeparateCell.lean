import Peak.CSeparateInterface

/-! Separation estimate for the mean product on a single cell. -/
noncomputable section
namespace Peak.Grid

variable {d : Shape} {n : ℕ} {Ω : Type} [Fintype Ω] {C η : ℝ}
  {u : Fin n → Ω → Tone d} {G : Grid d n}

private theorem abs_avg_le_mul {α : Type} [Fintype α] {X Y : α → ℝ} {a : ℝ}
    (h : ∀ i, |X i| ≤ a * Y i) : |avg X| ≤ a * avg Y := by
  unfold avg
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card α) : (0 : ℝ) ≤ _),
    ← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => h i)) (by positivity)

private theorem mean_cell_band (hu : ToneLaw n C η u) (q : Cell d n)
    (i j : Fin d.p) (g h : D d) (W V : Weight d) (x : E d) (k : Fin n) :
    avg (fun b => dot (G.pulse q (u k b) i g W x) (G.pulse q (u k b) j h V x)) =
      G.amp ^ 2 * ((G.bump q (g x) * W k.val (g x)) * (G.bump q (h x) * V k.val (h x))) *
        avg (fun b => (u k b).eval i (g x) * (u k b).eval j (h x) *
          dot (ampT (fderiv ℝ (g : E d → E d) x) (u k b).θ)
              (ampT (fderiv ℝ (h : E d → E d) x) (u k b).θ)) := by
  unfold avg
  rw [← mul_div_assoc, Finset.mul_sum]
  refine congrArg (fun z : ℝ => z / (Fintype.card Ω : ℝ)) (Finset.sum_congr rfl ?_)
  intro b _
  simp only [dot, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [pulse, hu.idx]
  ring

/-- A near band has zero mask product, and the surviving bands are controlled
by the absolute far-band estimate in the tone law. -/
theorem mean_cell_le (hu : ToneLaw n C η u) (q : Cell d n) (i j : Fin d.p)
    (g h : D d) (W V : Weight d) (x : E d)
    (hg : MatOK C (fderiv ℝ (g : E d → E d) x))
    (hh : MatOK C (fderiv ℝ (h : E d → E d) x))
    (hd : dist (g x) (h x) ≤ C)
    (hW : ∀ k, |W k (g x)| ≤ 1) (hV : ∀ k, |V k (h x)| ≤ 1)
    (bg : |G.bump q (g x)| ≤ 1) (bh : |G.bump q (h x)| ≤ 1)
    (hs : ∀ k : Fin n, band n k.val * dist (g x) (h x) < 1 →
      W k.val (g x) = 0 ∨ V k.val (h x) = 0) :
    |avg (fun k : Fin n => avg (fun b =>
      dot (G.pulse q (u k b) i g W x) (G.pulse q (u k b) j h V x)))| ≤ G.amp^2 * η := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hu.far i j _ _ hg hh (g x) (h x) hd) (sq_nonneg G.amp))
  apply abs_avg_le_mul
  intro k
  rw [mean_cell_band hu]
  by_cases he : 1 ≤ band n k.val * dist (g x) (h x)
  · rw [ite_eq_left he, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg G.amp)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply mul_le_of_le_one_right (sq_nonneg G.amp)
    rw [abs_mul, abs_mul, abs_mul]
    exact mul_le_one₀ (mul_le_one₀ bg (abs_nonneg _) (hW k.val)) (by positivity)
      (mul_le_one₀ bh (abs_nonneg _) (hV k.val))
  · rw [ite_eq_right he]
    rcases hs k (lt_of_not_ge he) with hzero | hzero <;> simp [hzero]

end Peak.Grid
