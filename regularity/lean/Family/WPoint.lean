import Family.WBounds
import Family.CMatProof
import Family.PMarginal

/-! Pointwise expectations for the two-colour grid observables. -/
noncomputable section
namespace HTFamily
namespace WPoint

private lemma avg_scale {I : Type} [Fintype I] (d : ℝ) (f : I → ℝ) :
    avg (fun i => d * f i) = d * avg f := by
  unfold avg
  rw [← Finset.mul_sum, mul_div_assoc]

private lemma avg_sub {I : Type} [Fintype I] (f g : I → ℝ) :
    avg (fun i => f i - g i) = avg f - avg g := by
  unfold avg
  rw [Finset.sum_sub_distrib, sub_div]

private lemma avg_abs {I : Type} [Fintype I] [Nonempty I] {f : I → ℝ} {b : ℝ}
    (h : ∀ i, |f i| ≤ b) : |avg f| ≤ b := by
  have hc : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [avg, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  calc
    |∑ i, f i| ≤ ∑ i, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : I, b := Finset.sum_le_sum fun i _ => h i
    _ = b * (Fintype.card I : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]

variable {d n : ℕ} {x : E d} {r β a L C K η t : ℝ} {G : Grid d n}
  {Ω : Type} [Fintype Ω] [Nonempty Ω] {u : Ω → Tone d}

private def residual (A B : Matrix d) (i j : Fin 2) (v w : E d) (q s : Tone d) : ℝ :=
  (q.eval i v * s.eval j w) * dot (ampT A q.θ) (ampT B s.θ) -
    if i = j then (q.eval 0 v * s.eval 0 w) * (Real.sqrt A.det * Real.sqrt B.det) else 0

private lemma eval_le (q : Tone d) (i : Fin 2) (v : E d) : |q.eval i v| ≤ 1 := by
  unfold Tone.eval
  split
  · exact Real.abs_cos_le_one _
  · simp

omit [Nonempty Ω] in
private lemma separate (hu : ToneLaw n C η u)
    (A B : Matrix d) (i j : Fin 2) (v w : E d) (q : Tone d) :
    avg (fun m => residual A B i j v w q (u m)) = 0 := by
  have h (l : Fin 2) (b : ℝ) (F : E d → ℝ) :
      avg (fun m => (b * (u m).eval l w) * F (u m).θ) = 0 := by
    simp only [mul_assoc, avg_scale, hu.zero, mul_zero]
  have h1 := h j (q.eval i v) (fun θ => dot (ampT A q.θ) (ampT B θ))
  have h2 := h 0 (q.eval 0 v) (fun _ => Real.sqrt A.det * Real.sqrt B.det)
  by_cases he : i = j
  · simp only [residual, ite_eq_left he, avg_sub]
    exact (congrArg₂ (· - ·) h1 h2).trans (sub_self 0)
  · simp only [residual, ite_eq_right he, sub_zero]
    exact h1

private lemma separate_avg (hu : ToneLaw n C η u)
    (A B : Matrix d) (i j : Fin 2) (v w : E d) {l m : Cell d n} (hne : l ≠ m) :
    avg (fun z : Cell d n → Ω => residual A B i j v w (u (z l)) (u (z m))) = 0 := by
  rw [wave_avg_two hne (fun a b => residual A B i j v w (u a) (u b))]
  simp only [separate hu]
  simp [avg]

omit [Nonempty Ω] in
private lemma diag_avg (hu : ToneLaw n C η u) (A B : Matrix d)
    (i : Fin 2) (v w : E d) :
    avg (fun m => residual A B i i v w (u m) (u m)) =
      avg (fun m => ((u m).eval i v * (u m).eval i w) * mixCost A B (u m).θ) := by
  let c := Real.sqrt A.det * Real.sqrt B.det
  have h (l : Fin 2) :
      avg (fun m => ((u m).eval l v * (u m).eval l w) * c) =
        c * avg (fun m => (u m).eval 0 v * (u m).eval 0 w) := by
    simp_rw [mul_comm _ c]
    rw [avg_scale, hu.equal l]
  simp only [residual, ite_true, mixCost, mul_sub, avg_sub]
  rw [h i, h 0]

private lemma mix_avg (hu : ToneLaw n C η u) (hm : MatCost d C K)
    (hK : 1 ≤ K) (hη : 0 < η) {A B : Matrix d} (hA : MatOK C A) (hB : MatOK C B)
    (i : Fin 2) {v w : E d} (hd : dist v w ≤ 1) :
    |avg (fun m => residual A B i i v w (u m) (u m))| ≤ K * (η + ‖A - B‖) := by
  let f := fun m => (u m).eval i v * (u m).eval i w
  let g := fun m => f m * mixCost A B (u m).θ
  let h := fun m => f m * sameCost A (u m).θ
  have hdiff : |avg g - avg h| ≤ K * ‖A - B‖ := by
    rw [← avg_sub]
    apply avg_abs
    intro m
    have hf : |f m| ≤ 1 := by
      unfold f; rw [abs_mul]
      exact mul_le_one₀ (eval_le _ _ _) (abs_nonneg _) (eval_le _ _ _)
    change |f m * mixCost A B (u m).θ - f m * sameCost A (u m).θ| ≤ _
    rw [← mul_sub, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hf).trans
      (hm.mix A B (u m).θ hA hB (hu.valid m).unit)
  have hh : |avg h| ≤ η := hu.diag i A hA v w hd
  rw [diag_avg hu]
  change |avg g| ≤ _
  calc
    |avg g| = |avg g - avg h + avg h| := by rw [sub_add_cancel]
    _ ≤ |avg g - avg h| + |avg h| := abs_add_le _ _
    _ ≤ K * ‖A - B‖ + η := add_le_add hdiff hh
    _ ≤ K * (η + ‖A - B‖) := by nlinarith

private lemma same_avg (hu : ToneLaw n C η u) (hm : MatCost d C K)
    (hK : 1 ≤ K) (hη : 0 < η) {A B : Matrix d} (hA : MatOK C A) (hB : MatOK C B)
    (i j : Fin 2) {v w : E d} (hd : dist v w ≤ 1) (l : Cell d n) :
    |avg (fun z : Cell d n → Ω => residual A B i j v w (u (z l)) (u (z l)))| ≤
      K * (η + ‖A - B‖) := by
  rw [wave_avg_one l (fun m => residual A B i j v w (u m) (u m))]
  by_cases he : i = j
  · subst j
    exact mix_avg hu hm hK hη hA hB i hd
  have hz (m : Ω) : residual A B i j v w (u m) (u m) = 0 := by
    have hz : (u m).eval i v * (u m).eval j w = 0 := by
      by_cases hi : i = (u m).color
      · have hj : j ≠ (u m).color := fun H => he (hi.trans H.symm)
        simp [Tone.eval, hj]
      · simp [Tone.eval, hi]
    simp [residual, hz, he]
  simp only [hz, avg, Finset.sum_const_zero, zero_div, abs_zero]
  exact mul_nonneg (le_trans zero_le_one hK) (add_nonneg hη.le (norm_nonneg _))

private def Active (G : Grid d n) (y : E d) (l : Cell d n) : Prop :=
  ∀ m, m ≠ l → G.bump m y = 0

private lemma point_cell (hG : GridData x r β a L G) (y : E d) :
    ∃ l : Cell d n, Active G y l := by
  by_cases h : ∃ i, G.bump i y ≠ 0
  · obtain ⟨i, hi⟩ := h
    refine ⟨i, ?_⟩
    intro j hj
    by_contra hn
    exact Set.disjoint_left.mp (hG.sep hj) (subset_tsupport _ hn) (subset_tsupport _ hi)
  · push Not at h
    exact ⟨fun _ => ⟨0, by positivity⟩, fun l _ => h l⟩

private lemma point_wave {y : E d} {l : Cell d n} (hl : Active G y l)
    (z : Cell d n → Tone d) (i : Fin 2) :
    G.wave z i y = G.amp * G.bump l y * (z l).eval i y := by
  unfold Grid.wave
  rw [Finset.sum_eq_single l]
  · intro m _ hne
    simp [hl m hne]
  · simp

private lemma point_tensor {f : D d} {y : E d} {l : Cell d n} (hl : Active G (f y) l)
    (z : Cell d n → Tone d) (i : Fin 2) :
    G.tensor z i f y = fun q => G.amp * G.bump l (f y) * (z l).eval i (f y) *
      ampT (fderiv ℝ (f : E d → E d) y) (z l).θ q := by
  funext q
  unfold Grid.tensor ampT jac
  rw [Finset.sum_eq_single l]
  · exact mul_left_comm _ _ _
  · intro m _ hne
    simp [hl m hne]
  · simp

private lemma point_dot (b c : ℝ) (v w : Tensor d) :
    dot (fun l => b * v l) (fun l => c * w l) = (b*c)*dot v w := by
  unfold dot
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

private def coeff (G : Grid d n) (p : ProbeCfg d C) (y : E d) (l m : Cell d n) :=
  p.w y * (G.amp * G.bump l (p.g y)) * (G.amp * G.bump m (p.h y))

private lemma coeff_bound (hG : GridData x r β a L G) (ha : 0 < a) (hc : 1 ≤ C)
    (p : ProbeCfg d C) (y : E d) (l m : Cell d n) :
    |coeff G p y l m| ≤ C * a^2 := by
  have hC : 0 ≤ C := le_trans zero_le_one hc
  have h (b : Cell d n) (q : E d) : |G.amp * G.bump b q| ≤ a := by
    rw [abs_mul, hG.amp, abs_of_pos ha]
    exact mul_le_of_le_one_right ha.le (hG.le b q)
  rw [coeff, abs_mul, abs_mul, sq, ← mul_assoc]
  exact mul_le_mul (mul_le_mul (p.cw y) (h l _) (abs_nonneg _) hC)
    (h m _) (abs_nonneg _) (mul_nonneg hC ha.le)

private lemma gram_eq (p : ProbeCfg d C) (i j : Fin 2) (y : E d) {l m : Cell d n}
    (hl : Active G (p.g y) l) (hm : Active G (p.h y) m) (z : Cell d n → Tone d) :
    pt p (.gram i j) G z y = coeff G p y l m *
      residual (fderiv ℝ (p.g : E d → E d) y) (fderiv ℝ (p.h : E d → E d) y)
        i j (p.g y) (p.h y) (z l) (z m) := by
  rw [pt, point_tensor (f := p.g) (y := y) hl, point_tensor (f := p.h) (y := y) hm,
    point_dot, point_wave hl, point_wave hm]
  unfold residual coeff jac
  split <;> ring

private lemma point_mass (hG : GridData x r β a L G) (hu : ToneLaw n C η u)
    (p : ProbeCfg d C) (y : E d) :
    avg (fun z => pt p .mass G (sample u z) y) = centerPt G .mass y := by
  obtain ⟨l, hl⟩ := point_cell hG y
  have hsum : (∑ j, G.bump j y ^ 2) = G.bump l y ^ 2 := by
    rw [Finset.sum_eq_single l]
    · intro m _ hne
      simp [hl m hne]
    · simp
  simp only [pt, centerPt, point_wave hl, sample, hsum, mul_pow]
  rw [avg_scale, wave_avg_one l (fun m => (u m).eval 0 y ^ 2), hu.energy]
  ring

private lemma point_weak (hG : GridData x r β a L G) (hu : ToneLaw n C η u)
    (p : ProbeCfg d C) (i : Fin 2) (q : Ind d) (y : E d) :
    avg (fun z => pt p (.weak i q) G (sample u z) y) = 0 := by
  obtain ⟨l, hl⟩ := point_cell hG (p.g y)
  let F := fun θ => ampT (fderiv ℝ (p.g : E d → E d) y) θ q
  let b := p.w y * (G.amp * G.bump l (p.g y))
  have he (z : Cell d n → Ω) :
      pt p (.weak i q) G (sample u z) y =
        b * ((u (z l)).eval i (p.g y) * F (u (z l)).θ) := by
    rw [pt, point_tensor (f := p.g) (y := y) hl]
    unfold sample b F
    ring
  simp only [he, avg_scale]
  rw [wave_avg_one l (fun m => (u m).eval i (p.g y) * F (u m).θ), hu.zero, mul_zero]

private lemma pay_nonneg (p : ProbeCfg d C) (t : ℝ) (y : E d) : 0 ≤ pay p t y := by
  unfold pay
  split
  · exact norm_nonneg _
  · exact le_rfl

variable [NeZero d]

private lemma point_gram (hG : GridData x r β a L G) (hu : ToneLaw n C η u)
    (ha : 0 < a) (hc : 1 ≤ C) (hm : MatCost d C K) (hK : 1 ≤ K)
    (hη : 0 < η) (ht : 2 * (L * (wh n ^ 8)⁻¹) ≤ t) (ht' : t ≤ 1)
    (p : ProbeCfg d C) (i j : Fin 2) (y : E d) :
    |avg (fun z => pt p (.gram i j) G (sample u z) y)| ≤
      (C * a^2 * K) * (η + pay p t y) := by
  have hC : 0 ≤ C := zero_le_one.trans hc
  have hpos : 0 ≤ (C * a^2 * K) * (η + pay p t y) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC (sq_nonneg _)) (zero_le_one.trans hK))
      (add_nonneg hη.le (pay_nonneg p t y))
  obtain ⟨l, hl⟩ := point_cell hG (p.g y)
  obtain ⟨m, hm'⟩ := point_cell hG (p.h y)
  simp only [gram_eq p i j y hl hm', sample, avg_scale]
  by_cases hne : l ≠ m
  · rw [separate_avg hu _ _ i j _ _ hne, mul_zero, abs_zero]
    exact hpos
  have hlt : l = m := not_ne_iff.mp hne
  subst m
  by_cases hv : G.bump l (p.g y) = 0
  · simpa [coeff, hv] using hpos
  by_cases hw : G.bump l (p.h y) = 0
  · simpa [coeff, hw] using hpos
  have hd : dist (p.g y) (p.h y) ≤ t := by
    have h1 := Metric.mem_closedBall.mp (hG.outer l (subset_tsupport _ hv))
    have h2 := Metric.mem_closedBall.mp (hG.outer l (subset_tsupport _ hw))
    have h3 := dist_triangle_right (p.g y) (p.h y) (G.center l)
    linarith only [h1, h2, h3, ht]
  rw [abs_mul, pay, ite_eq_left hd, mul_assoc (C * a^2)]
  exact mul_le_mul (coeff_bound hG ha hc p y l l)
    (same_avg hu hm hK hη (p.cg.matOK y) (p.ch.matOK y) i j (hd.trans ht') l)
    (abs_nonneg _) (mul_nonneg hC (sq_nonneg _))

end WPoint

open WPoint in
theorem wave_point {d : ℕ} [NeZero d] (hm : MatCosts d) : WavePoint d := by
  intro C a hc ha
  obtain ⟨K, hK, hcost⟩ := hm C hc
  let b := max 1 (C * a^2 * K)
  have hb : 1 ≤ b := le_max_left _ _
  refine ⟨b, hb, ?_⟩
  intro x r β L η t n G Ω _ _ u hG hu hη ht ht' p k y
  have hp := add_nonneg hη.le (pay_nonneg p t y)
  have hpos := mul_nonneg (zero_le_one.trans hb) hp
  cases k with
  | mass =>
    rw [point_mass hG hu, sub_self, abs_zero]
    exact hpos
  | weak i l =>
    simp only [centerPt, sub_zero]
    rw [point_weak hG hu, abs_zero]
    exact hpos
  | gram i j =>
    simp only [centerPt, sub_zero]
    exact (point_gram hG hu ha hc hcost hK hη ht ht' p i j y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)

end HTFamily
