import Peak.WSecondPoint
import Peak.WAvgs

/-! # Pointwise first-moment comparison with the transported mask mass -/

noncomputable section
namespace Peak.FirstPoint
open Peak.W

variable {d : Shape} {n : ℕ} {C η t a r β L : ℝ} {G : Grid d n} {g : D d}
  {Ω : Type} [Fintype Ω] [Nonempty Ω] {u : Fin n → Ω → Tone d} {x : E d}
  {W : Weight d}

/-- The half-height restriction converts a linear bump into a squared bump. -/
private lemma scale {b w J z p : ℝ} (hp : 0 < p) (ha : 0 < a)
    (ht : 0 < t) (hb : 1/2 ≤ b) (hw : 0 ≤ w) (hJ : 0 < J)
    (hz : z ≤ (5 + a/(2*p)) * t) :
    a*b*w*J*z ≤ ((20*p/a+2)*t) * (J * (a^2*b^2*w/(2*p))) := by
  have hb0 : 0 ≤ b := le_trans (by norm_num : (0 : ℝ) ≤ 1/2) hb
  have hk : 5 + a/(2*p) ≤ (20*p/a+2) * (a*b/(2*p)) := by
    calc
      _ = (20*p/a+2) * (a*(1/2)/(2*p)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb ha.le) (by positivity))
        (by positivity)
  calc
    _ ≤ a*b*w*J*((20*p/a+2) * (a*b/(2*p)) * t) :=
      mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_right hk ht.le))
        (by positivity)
    _ = _ := by ring

private lemma angular (hu : ToneLaw n C η u) (hg : ctrl C g)
    (ht : 0 < t) (ht' : t ≤ 1)
    (he : η ≤ a / (2*(d.p:ℝ)) * t^d.p)
    (k : Fin n) (y : E d) (hJ : (jac g y)⁻¹ ≤ 4 * t ^ d.p) :
    avg (fun b => ‖dual (trans (fderiv ℝ (g : E d → E d) y) (u k b).θ)‖ ^ d.d) ≤
      (5 + a/(2*(d.p:ℝ))) * t := by
  have ht1 : t^(d.p-1)*t = t^d.p := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ d.p by have := d.hp; omega)]
  apply le_of_mul_le_mul_left _ (pow_pos ht (d.p-1))
  apply (hu.first k (hg.matOK y) ht.le ht').trans
  change t^d.p + (jac g y)⁻¹ + η ≤ _
  rw [mul_left_comm, ht1]
  linarith only [hJ, he]

/-- On a nonzero mask the inverse Jacobian is at most four bin volumes.
Off the mask both integrands vanish, regardless of the size of the determinant. -/
theorem point (hG : GridData x r β a L G) (hu : ToneLaw n C η u) (hg : ctrl C g)
    (ha : 0 < a) (ht : 0 < t) (ht' : t ≤ 1) (he : η ≤ a / (2*(d.p:ℝ)) * t^d.p)
    (y : E d) (hw : ∀ k, 0 ≤ W k (g y))
    (hfloor : ∀ k, W k (g y) ≠ 0 → 1/2 ≤ G.total (g y))
    (hs : ∀ k, W k (g y) ≠ 0 → (jac g y)⁻¹ ≤ 4*t^d.p) :
    G.meanFirst u g W y ≤
      ((20*d.p:ℝ)/a + 2) * t * (jac g y * avg (fun k : Fin n =>
        G.amp^2 * (G.total (g y))^2 * W k.val (g y) / (2*(d.p:ℝ)))) := by
  let Z (k : Fin n) := avg (fun b =>
    ‖dual (trans (fderiv ℝ (g : E d → E d) y) (u k b).θ)‖ ^ d.d)
  have hmean : G.meanFirst u g W y =
      avg (fun k : Fin n => G.amp * G.total (g y) * W k.val (g y) * jac g y * Z k) := by
    obtain ⟨q,hq,htot⟩ := SecondPoint.active hG (g y)
    rw [Grid.meanFirst, Finset.sum_eq_single q]
    · apply avg_congr
      intro k
      unfold Z
      rw [← avg_scale]
      apply avg_congr
      intro b
      rw [Grid.firstCell, hu.idx, htot]
    · intro j _ hj
      simp [Grid.firstCell, hq j hj, avg]
    · simp
  rw [hmean, ← avg_scale, ← avg_scale]
  apply avg_mono
  intro k
  by_cases hz : W k.val (g y) = 0
  · simp [hz]
  rw [hG.amp]
  have hp : 0 < (d.p:ℝ) := Nat.cast_pos.mpr (by have := d.hp; omega)
  exact scale hp ha ht (hfloor k.val hz) (hw k.val) (hg.det_pos y)
    (angular hu hg ht ht' he k y (hs k.val hz))

end Peak.FirstPoint
