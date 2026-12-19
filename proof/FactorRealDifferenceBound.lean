import FactorRealDifference

/-!
# Quantitative composition difference without loss on the inner map

The asymmetric estimate is obtained by rescaling only the outer field.
The two low norms may be completely different.
-/

noncomputable section
namespace HaefligerThurston.Factor.Coordinates
open MeasureTheory Set Metric Partitions Geometry Geometry.Data
open scoped ContDiff

variable {I : Type*} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {u f : Space I → Space I} {T : Space I ≃ₜ Space I}
  {A B : ℝ} {r : ℕ}

structure LowSize (f : Space I → Space I) (A : ℝ) : Prop where
  value : ∀ x, ‖f x‖ ≤ A
  first : ∀ x, ‖fderiv ℝ f x‖ ≤ A
  second : ∀ x, ‖components I f 2 x‖ ≤ A

lemma LowSize.mono (h : LowSize f A) (ha : A ≤ B) : LowSize f B :=
  ⟨fun x => (h.value x).trans ha,fun x => (h.first x).trans ha,fun x => (h.second x).trans ha⟩

lemma LowSize.scale (h : LowSize f A) (hf : ContDiff ℝ ∞ f) (hb : 0 ≤ B) :
    LowSize (B • f) (B*A) := by
  constructor
  · intro x
    rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left (h.value x) hb
  · intro x
    rw [fderiv_const_smul (hf.differentiable (by simp) x),norm_smul,Real.norm_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left (h.first x) hb
  · intro x
    rw [components_scale hf,norm_smul,Real.norm_of_nonneg hb]
    exact mul_le_mul_of_nonneg_left (h.second x) hb

lemma LowSize.nonneg (h : LowSize f A) : 0 ≤ A := (norm_nonneg _).trans (h.value 0)

omit [μ.IsAddHaarMeasure] in
lemma total_scale (hf : ContDiff ℝ ∞ f) {t : ℝ} (ht : 0 ≤ t) (r : ℕ) :
    Coordinates.total μ r (t • f) = t * Coordinates.total μ r f := by
  unfold Coordinates.total
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => order_scale μ hf ht k)

theorem difference_uniform (hr : 3 < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f u : Space I → Space I} {T : Space I ≃ₜ Space I} {A H : ℝ},
      SmallMap T u → WithinTwo u → ContDiff ℝ ∞ f → WithinTwo f →
      0 < A → A ≤ 1 → A ≤ H → LowSize f A → LowSize u A →
      Coordinates.total μ (r+1) f ≤ H → Coordinates.total μ r u ≤ H →
      orderNorm μ r (f ∘ T - f) ≤ C*A*H := by
  let J := (2:ℝ)^Module.finrank ℝ (Space I)
  have hJ : 1 ≤ J := one_le_pow₀ (by norm_num)
  have hB := isCompact_closedBall (0:Space I) 2
  obtain ⟨D,hD,hd⟩ := array_gain μ hB hB hr (by norm_num : (1:ℝ) ≤ 2) hJ
  let C := tensorCost I r * Real.sqrt J + segmentCost I + 1 + Real.sqrt D
  have htc := tensorCost_nn (I:=I) r
  have hsc := segmentCost_nn (I:=I)
  have hc : 1 ≤ C := by
    unfold C
    exact (le_add_of_nonneg_left (add_nonneg (mul_nonneg htc (Real.sqrt_nonneg _)) hsc)).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  refine ⟨C,hc,?_⟩
  intro f u T A H ht hu hf hk ha ha' hh hl hl' htop htop'
  have hH := ha.trans_le hh
  have h := ht.change hu
  have h₁ : Controls μ (closedBall (0:Space I) 2) (closedBall (0:Space I) 2) r 2 J A H f u T :=
    ⟨ha,ha',hh,hf,ht.smooth,ht.forward,ht.inverse,hk.support,hu.support,h.outside,
      hl.second,hl'.second,(order_le_total μ (by omega) _).trans htop,
      (order_le_total μ (by omega) _).trans htop',h.speed,h.jacobian μ,h.affine⟩
  have hpre : L2Bound μ (fun x => ‖components I f r (T x)‖) (Real.sqrt J * H) :=
    ⟨((components_smooth hf r).continuous.comp T.continuous).norm,
      ((component_compact hk.compact r).comp_homeomorph T).norm,
      (pull_size μ hf hk.compact ht.inverse h₁.jacobian (zero_le_one.trans hJ) r).trans
        (mul_le_mul_of_nonneg_left ((order_le_total μ (Nat.le_succ _) _).trans htop)
          (Real.sqrt_nonneg _))⟩
  have hz (x : Space I) (hx : x ∉ closedBall (0:Space I) 2) : jetJump f u r x = 0 := by
    rw [jetJump,hu.support _ hx,add_zero,sub_self,norm_zero]
  have hj : L2Bound μ (jetJump f u r) (segmentCost I * A * H) :=
    ⟨jetJump_continuous hf ht.smooth r,HasCompactSupport.intro hB hz,
      (segment_jump μ hB hf hk.compact ht.smooth ht.half ha.le
        (fun x _ => hl'.value x) r hz).trans
        (mul_le_mul_of_nonneg_left ((order_le_total μ le_rfl _).trans htop)
          (mul_nonneg hsc ha.le))⟩
  have hi : L2Bound μ (fun x => ‖components I u r x‖) H :=
    ⟨(components_smooth ht.smooth r).continuous.norm,(component_compact hu.compact r).norm,
      (order_le_total μ le_rfl _).trans htop'⟩
  have herr : L2Bound μ (fun x => ‖errorArray f T r x‖) (Real.sqrt D * (A*H)) := by
    refine ⟨(error_continuous h₁).norm,(error_compact hB hB (by omega) h₁).norm,?_⟩
    rw [size,Real.sqrt_le_iff,mul_pow,Real.sq_sqrt hD]
    exact ⟨by positivity,hd h₁⟩
  have hs := (((hpre.scale (mul_nonneg htc ha.le)).add hj).add (hi.scale ha.le)).add herr
  apply (hs.certify (difference_point hf ht hu ha.le hl'.first hl.first (by omega))).trans
  unfold C
  exact le_of_eq (by ring)

/-- The small inner norm B multiplies the high outer norm. The small
outer norm A multiplies the high inner norm. The case A=0 is included. -/
theorem difference_asymmetric (hr : 3 < r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f u : Space I → Space I} {T : Space I ≃ₜ Space I} {A B : ℝ},
      SmallMap T u → WithinTwo u → ContDiff ℝ ∞ f → WithinTwo f →
      0 < B → B ≤ 1 → LowSize f A → LowSize u B →
      orderNorm μ r (f ∘ T - f) ≤ C *
        (B * Coordinates.total μ (r+1) f + A * Coordinates.total μ r u + A*B) := by
  obtain ⟨C,hC,hc⟩ := difference_uniform μ hr
  refine ⟨C,hC,?_⟩
  intro f u T A B ht hu hf hk hb hb' ha hl
  have hc' := zero_le_one.trans hC
  have hn := total_nn μ (r+1) f
  have hn' := total_nn μ r u
  rcases ha.nonneg.eq_or_lt with hz|hp
  · have he : f = 0 := by
      funext x
      exact norm_le_zero_iff.mp ((ha.value _).trans hz.ge)
    have hzero : f ∘ T - f = 0 := by rw [he,sub_zero]; rfl
    rw [hzero,order_zero,← hz]
    positivity
  let t := B/A
  have ht' : 0 < t := div_pos hb hp
  have hs := ha.scale hf ht'.le
  have he : t*A = B := div_mul_cancel₀ _ hp.ne'
  rw [he] at hs
  let H := t * Coordinates.total μ (r+1) f + Coordinates.total μ r u + B
  have h₀ : B ≤ H := le_add_of_nonneg_left (by positivity)
  have hx : Coordinates.total μ (r+1) (t • f) ≤ H := by
    rw [total_scale μ hf ht'.le]; unfold H; linarith
  have hy : Coordinates.total μ r u ≤ H := by unfold H; linarith [mul_nonneg ht'.le hn]
  have htf : ContDiff ℝ ∞ (t • f) := hf.const_smul t
  have htk : WithinTwo (t • f) := fun x h => by rw [Pi.smul_apply,hk _ h,smul_zero]
  have bound := hc ht hu htf htk hb hb' h₀ hs hl hx hy
  have eq : (t • f) ∘ T - t • f = t • (f ∘ T - f) := by
    rw [smul_sub]; rfl
  rw [eq,order_scale μ (show ContDiff ℝ ∞ (f ∘ T - f) from (hf.comp ht.forward).sub hf) ht'.le]
    at bound
  apply le_of_mul_le_mul_left _ ht'
  apply bound.trans
  unfold H t
  exact le_of_eq (by field_simp)

end HaefligerThurston.Factor.Coordinates
