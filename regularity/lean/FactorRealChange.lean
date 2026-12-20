import FactorRealCompose

/-!
# Substitution on compactly supported smooth changes of variables

One fixed-order smallness bound suffices for the sharp composition
estimate. Both inputs use the same radius-two ball.
-/

noncomputable section
namespace HaefligerThurston.Factor.Coordinates
open MeasureTheory Set Metric Partitions Geometry Geometry.Data
open scoped ContDiff

variable {I : Type*} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {g u : Space I → Space I} {T : Space I ≃ₜ Space I} {r : ℕ}
  {M J A H L : ℝ}

def WithinTwo (g : Space I → Space I) : Prop := ∀ x, 2 < ‖x‖ → g x = 0

omit [DecidableEq I] in
lemma WithinTwo.support (hg : WithinTwo g) : ∀ x ∉ closedBall (0:Space I) 2, g x = 0 :=
  fun x hx => hg x (by simpa [mem_closedBall_zero_iff] using hx)

omit [DecidableEq I] in
lemma WithinTwo.compact (hg : WithinTwo g) : HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_closedBall ..) hg.support

omit [μ.IsAddHaarMeasure] in
lemma order_zero (r : ℕ) : orderNorm μ r (0 : Space I → Space I) = 0 := by
  have h : ContDiff ℝ ∞ (0 : Space I → Space I) := contDiff_const
  have hz : components I 0 r = 0 := by
    simpa only [sub_zero,sub_self] using components_sub h h r
  rw [orderNorm,hz]
  simp

/-- Both first derivatives are bounded. Higher derivative bounds are
derived from the displacements. -/
structure Change (M : ℝ) (T : Space I ≃ₜ Space I) (u : Space I → Space I) : Prop where
  value : ∀ x, T x = x + u x
  smooth : ContDiff ℝ ∞ u
  inverse : ContDiff ℝ ∞ (⇑T.symm)
  inside : WithinTwo u
  speed : ∀ x, ‖fderiv ℝ T x‖ ≤ M
  back : ∀ x, ‖fderiv ℝ T.symm x‖ ≤ M

namespace Change
variable (h : Change M T u)
include h

omit [DecidableEq I] in
lemma map_eq : ⇑T = id + u := funext h.value

omit [DecidableEq I] in
lemma forward : ContDiff ℝ ∞ (⇑T) := by rw [h.map_eq]; exact contDiff_id.add h.smooth

omit [DecidableEq I] in
lemma outside (x : Space I) (hx : x ∉ closedBall (0:Space I) 2) :
    T x ∉ closedBall (0:Space I) 2 := by
  rw [h.value,h.inside.support x hx,add_zero]
  exact hx

omit [DecidableEq I] in
lemma affine (d : ℕ) (hd : 2 ≤ d) (x : Space I) :
    iteratedFDeriv ℝ d T x = iteratedFDeriv ℝ d u x := by
  ext v
  rw [h.map_eq,add_top contDiff_id h.smooth,id_zero hd,zero_add]

include μ in
omit [DecidableEq I] in
lemma jacobian (x : Space I) :
    |(fderiv ℝ T.symm x).det| ≤ M ^ Module.finrank ℝ (Space I) :=
  det_bound μ _ (h.back x)

end Change

def LowSource (W : ℝ) : Prop :=
  ∀ v : Space I → Space I, ContDiff ℝ ∞ v → WithinTwo v →
    SmallJet (bottom I) v (W * total μ (2*bottom I) v)

variable {μ} {W : ℝ}

omit [μ.IsAddHaarMeasure] in
lemma LowSource.top (h : LowSource μ W) (hg : ContDiff ℝ ∞ g) (hs : WithinTwo g)
    (k : ℕ) (hk : k ≤ bottom I) (x : Space I) :
    ‖iteratedFDeriv ℝ k g x‖ ≤ W * total μ (2*bottom I) g :=
  (array_to_op hg k x).trans (h g hg hs k hk x)

omit [μ.IsAddHaarMeasure] in
lemma LowSource.deriv (h : LowSource μ W) (hg : ContDiff ℝ ∞ g) (hs : WithinTwo g)
    (x : Space I) : ‖fderiv ℝ g x‖ ≤ W * total μ (2*bottom I) g := by
  simpa only [norm_iteratedFDeriv_one] using h.top hg hs 1 (by unfold bottom; omega) x

omit [μ.IsAddHaarMeasure] in
lemma LowSource.zero_of_total (h : LowSource μ W) (hg : ContDiff ℝ ∞ g) (hs : WithinTwo g)
    (hr : 2*bottom I ≤ r) (hz : total μ r g = 0) : g = 0 := by
  have ht : total μ (2*bottom I) g = 0 :=
    le_antisymm ((total_mono μ hr g).trans hz.le) (total_nn ..)
  funext x
  have hh := h.top hg hs 0 (Nat.zero_le _) x
  rw [norm_iteratedFDeriv_zero,ht,mul_zero] at hh
  exact norm_le_zero_iff.mp hh

lemma Change.controls (h : Change M T u) (hW : 1 ≤ W) (hw : LowSource μ W)
    (hg : ContDiff ℝ ∞ g) (hs : WithinTwo g) (hr : 2*bottom I < r)
    (h₁ : W * total μ (2*bottom I) g ≤ 1)
    (h₂ : W * total μ (2*bottom I) u ≤ 1)
    (hn : 0 < total μ r g + total μ (r-1) u) :
    let H := W * (total μ r g + total μ (r-1) u)
    Controls μ (closedBall (0:Space I) 2) (closedBall (0:Space I) 2) r
      M (M ^ Module.finrank ℝ (Space I)) (min 1 H) H g u T := by
  have hW' := zero_lt_one.trans_le hW
  let H := W * (total μ r g + total μ (r-1) u)
  have hH : 0 < H := mul_pos hW' hn
  have h₀ := total_nn μ r g
  have hu := total_nn μ (r-1) u
  have hq : 2 ≤ bottom I := by unfold bottom; omega
  have htop : total μ r g + total μ (r-1) u ≤ H := le_mul_of_one_le_left hn.le hW
  refine ⟨lt_min zero_lt_one hH,min_le_left ..,min_le_right ..,hg,h.smooth,h.forward,h.inverse,
    hs.support,h.inside.support,h.outside,?_,?_,?_,?_,h.speed,h.jacobian μ,h.affine⟩
  · intro x
    apply (hw g hg hs 2 hq x).trans
    exact le_min h₁ (mul_le_mul_of_nonneg_left
      ((total_mono μ hr.le g).trans (le_add_of_nonneg_right hu)) hW'.le)
  · intro x
    apply (hw u h.smooth h.inside 2 hq x).trans
    exact le_min h₂ (mul_le_mul_of_nonneg_left
      ((total_mono μ (by omega : 2*bottom I ≤ r-1) u).trans
        (le_add_of_nonneg_left h₀)) hW'.le)
  · exact (order_le_total μ (by omega : r-1 ≤ r) g).trans
      ((le_add_of_nonneg_right hu).trans htop)
  · exact (order_le_total μ le_rfl u).trans ((le_add_of_nonneg_left h₀).trans htop)

variable (μ)

lemma low_source [Nonempty I] : ∃ W : ℝ, 1 ≤ W ∧ LowSource μ W := by
  obtain ⟨W,hW,h⟩ := low_uniform μ
  refine ⟨W,hW,fun g hg hs => ?_⟩
  rw [← budget_bottom]
  exact h g hg hs

/-- A tame composition with the sharp inner coefficient. The order
dependent constant is independent of the input sizes. -/
theorem tame_compose (hW : 1 ≤ W) (hw : LowSource μ W) (hm : 1 ≤ M) (hr : 2*bottom I < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g u : Space I → Space I} {T : Space I ≃ₜ Space I} {L : ℝ},
      Change M T u → ContDiff ℝ ∞ g → WithinTwo g →
      W * total μ (2*bottom I) g ≤ 1 → W * total μ (2*bottom I) u ≤ 1 →
      (∀ z, ‖fderiv ℝ g z‖ ≤ L) →
      orderNorm μ r (g ∘ T) ≤ L * orderNorm μ r u + C * (total μ r g + total μ (r-1) u) := by
  let J := M ^ Module.finrank ℝ (Space I)
  have hJ : 1 ≤ J := one_le_pow₀ hm
  have hb := isCompact_closedBall (0:Space I) 2
  obtain ⟨C,hC,hc⟩ := composition_order μ hb hb (by unfold bottom at hr; omega : 3 < r) hm hJ
  have hM := zero_le_one.trans hm
  have hW' := zero_le_one.trans hW
  refine ⟨M^r * Real.sqrt J + C*W,by positivity,?_⟩
  intro g u T L ht hg hs h₁ h₂ hl
  have hL := (norm_nonneg _).trans (hl 0)
  have h₀ := total_nn μ r g
  have hu := total_nn μ (r-1) u
  rcases (add_nonneg h₀ hu).eq_or_lt with hz|hp
  · have he : g = 0 := hw.zero_of_total hg hs hr.le (by linarith)
    rw [← hz,mul_zero,add_zero,he]
    change orderNorm μ r 0 ≤ _
    rw [order_zero]
    exact mul_nonneg hL (order_nn ..)
  have hh := hc (ht.controls hW hw hg hs hr h₁ h₂ hp) hl
  apply hh.trans
  rw [add_mul (M^r * _),mul_assoc C]
  exact add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left
    ((order_le_total μ le_rfl g).trans (le_add_of_nonneg_right hu)) (by positivity)) le_rfl)

end HaefligerThurston.Factor.Coordinates
