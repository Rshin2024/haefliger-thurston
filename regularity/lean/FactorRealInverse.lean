import FactorRealReverse

/-!
# Tame inversion from finite endpoint estimates

The inverse equation is differentiated at each order. The coefficient
of the sole top derivative of the inverse displacement is at most 1/2.
The lower terms use the proved interpolation bounds.
-/

noncomputable section
namespace HaefligerThurston.Factor.Coordinates
open MeasureTheory Set Metric Partitions Geometry Geometry.Data Filter
open scoped ContDiff Topology

variable {I : Type*} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {f u : Space I → Space I} {T : Space I ≃ₜ Space I}
  {r q : ℕ} {M V E H : ℝ}

def Second (f : Space I → Space I) (E : ℝ) :=
  ∀ x, ‖components I f 2 x‖ ≤ min 1 E

lemma Second.mono (h : Second f E) (he : E ≤ H) : Second f H :=
  fun x => (h x).trans (min_le_min le_rfl he)

/-- Endpoint data with no strict positivity assumption on the budget. -/
theorem compose_endpoints (hm : 1 ≤ M) (hr : 3 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {g u : Space I → Space I} {T : Space I ≃ₜ Space I} {L H : ℝ},
      Change M T u → ContDiff ℝ ∞ g → WithinTwo g →
      Second g H → Second u H → orderNorm μ (r-1) g ≤ H → orderNorm μ (r-1) u ≤ H →
      (∀ z, ‖fderiv ℝ g z‖ ≤ L) →
      orderNorm μ r (g ∘ T) ≤ L * orderNorm μ r u + C * (orderNorm μ r g + H) := by
  let J := M ^ Module.finrank ℝ (Space I)
  have hJ : 1 ≤ J := one_le_pow₀ hm
  have hb := isCompact_closedBall (0:Space I) 2
  obtain ⟨C,hC,h⟩ := composition_order μ hb hb hr hm hJ
  let D := max (M^r * Real.sqrt J) C
  have hD : 0 ≤ D := hC.trans (le_max_right _ _)
  refine ⟨D,hD,?_⟩
  intro g u T L H ht hg hs h₂ h₂' h₃ h₃' hL
  have hn := (order_nn ..).trans h₃
  have bound (t : ℝ) (ht' : 0 < t) :
      orderNorm μ r (g ∘ T) ≤ L * orderNorm μ r u + D * (orderNorm μ r g + (H+t)) := by
    have hi : H ≤ H+t := le_add_of_nonneg_right ht'.le
    have hz : Controls μ (closedBall (0:Space I) 2) (closedBall (0:Space I) 2)
        r M J (min 1 (H+t)) (H+t) g u T :=
      ⟨lt_min zero_lt_one (by positivity),min_le_left ..,min_le_right ..,hg,ht.smooth,
        ht.forward,ht.inverse,hs.support,ht.inside.support,ht.outside,h₂.mono hi,h₂'.mono hi,
        h₃.trans hi,h₃'.trans hi,ht.speed,ht.jacobian μ,ht.affine⟩
    rw [mul_add D]
    exact (h hz hL).trans (add_le_add le_rfl (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (order_nn ..))
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))))
  have hlim : Tendsto (fun t => L * orderNorm μ r u + D * (orderNorm μ r g + (H+t)))
      (𝓝[>] 0) (𝓝 (L * orderNorm μ r u + D * (orderNorm μ r g + H))) := by
    simpa using (show Continuous (fun t => L * orderNorm μ r u + D * (orderNorm μ r g + (H+t)))
      by fun_prop).continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  exact ge_of_tendsto hlim (eventually_of_mem self_mem_nhdsWithin fun t ht => bound t ht)

/-- The one finite starting-order hypothesis is measured on the
inverse. It will be discharged by the preceding pointwise induction. -/
theorem reverse_tame (hr : 3 ≤ r) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f : Space I → Space I} {T : Space I ≃ₜ Space I} {E : ℝ},
      SmallMap T f → WithinTwo f → Second f E → Second (invMove T) E →
      orderNorm μ 3 (invMove T) ≤ E →
      orderNorm μ r (invMove T) ≤ C * (E + total μ r f) := by
  induction r, hr using Nat.le_induction with
  | base =>
    refine ⟨1,le_rfl,?_⟩
    intro f T E _ _ _ _ h
    rw [one_mul]
    exact h.trans (le_add_of_nonneg_right (total_nn ..))
  | succ r hr ih =>
    obtain ⟨P,hP,hp⟩ := ih
    obtain ⟨D,hD,hd⟩ := compose_endpoints μ
      (by norm_num : (1:ℝ) ≤ 2) (by omega : 3 < r+1)
    have hP' := zero_le_one.trans hP
    refine ⟨1 + 2*D*(1+P),le_add_of_nonneg_right (by positivity),?_⟩
    intro f T E ht hs h₂ h₂' h₃
    have he := (order_nn ..).trans h₃
    let B := E + total μ (r+1) f
    let H := P*B
    have hB : 0 ≤ B := add_nonneg he (total_nn ..)
    have hBH : B ≤ H := le_mul_of_one_le_left hB hP
    have eh : E ≤ H := (le_add_of_nonneg_right (total_nn ..)).trans hBH
    have htop : orderNorm μ (r+1-1) f ≤ H := by
      exact (order_le_total μ (by omega) f).trans ((le_add_of_nonneg_left he).trans hBH)
    have htop' : orderNorm μ (r+1-1) (invMove T) ≤ H := by
      rw [Nat.add_sub_cancel]
      exact (hp ht hs h₂ h₂' h₃).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (total_mono μ (Nat.le_succ _) _)) hP')
    have hc := hd (ht.reverse_change hs) ht.smooth hs (h₂.mono eh) (h₂'.mono eh)
      htop htop' ht.half
    have hz : orderNorm μ (r+1) (invMove T) = orderNorm μ (r+1) (f ∘ T.symm) := by
      rw [ht.inv_eq,order_neg μ (ht.smooth.comp ht.inverse)]
    rw [← hz] at hc
    have h₀ : orderNorm μ (r+1) f ≤ B :=
      (order_le_total μ le_rfl f).trans (le_add_of_nonneg_left he)
    change _ ≤ (1+2*D*(1+P))*B
    unfold H at hc
    linarith only [hc,mul_le_mul_of_nonneg_left h₀ hD,hB]

/-- The finite starting estimates for the inverse follow from the
forward sup bounds through order three. -/
theorem reverse_base {V : ℝ} (hV : 0 ≤ V) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {f : Space I → Space I} {T : Space I ≃ₜ Space I} {E : ℝ},
      SmallMap T f → WithinTwo f → 0 ≤ E → B*E ≤ 1 →
      (∀ j ≤ 3, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ V*E) →
      Second f (B*E) ∧ Second (invMove T) (B*E) ∧ orderNorm μ 3 (invMove T) ≤ B*E := by
  let P := Real.sqrt (Fintype.card (Fin 2 → I)) * V
  let A := reverseCost I 2 (reverseLimit I V 2) * V
  let D := reverseCost I 3 (reverseLimit I V 3) * V
  let Z := Real.sqrt (μ.real (closedBall (0:Space I) 2)) * D
  let B := max 1 (max P (max A Z))
  have hb : 1 ≤ B := le_max_left _ _
  have hp : P ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have ha : A ≤ B := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hz : Z ≤ B := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨B,hb,?_⟩
  intro f T E ht hs he hE hf
  have he' : E ≤ 1 := (le_mul_of_one_le_left he hb).trans hE
  refine ⟨?_,?_,?_⟩
  · intro x
    rw [min_eq_right hE]
    apply (op_to_array ht.smooth 2 x).trans
    apply (mul_le_mul_of_nonneg_left (hf 2 (by decide) x) (Real.sqrt_nonneg _)).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hp he
  · intro x
    rw [min_eq_right hE]
    exact (ht.reverse_uniform le_rfl hV he he'
      (fun j hj => hf j (by omega)) x).trans (mul_le_mul_of_nonneg_right ha he)
  · have hall (x : Space I) : ‖components I (invMove T) 3 x‖ ≤ D*E :=
      ht.reverse_uniform (by decide) hV he he' hf x
    apply (order_of_sup μ (isCompact_closedBall _ 2) (ht.reverse_change hs).inside.support hall).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hz he

end HaefligerThurston.Factor.Coordinates
