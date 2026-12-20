import FactorRealWord
import RapidEstimate

/-!
# Conversion between the homogeneous and uniform derivative bounds

The support of every entry lies in the radius-three ball. The same
fixed offset s suffices simultaneously at every output order.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry.Data Jets
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]

omit [DecidableEq I] in
lemma disk_support (u : Disk (Space I)) :
    ∀ x ∉ closedBall (0:Space I) 3, displacement u x = 0 :=
  fun x hx => displacement_support u x (by simpa [mem_closedBall_zero_iff] using hx)

theorem order_of_gauge (k : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ u : Disk (Space I),
      orderNorm μ k (displacement u) ≤ A * Rapid.gauge u.val k := by
  let V := Real.sqrt (μ.real (closedBall (0:Space I) 3))
  let P := Real.sqrt (Fintype.card (Fin k → I))
  refine ⟨max 1 (V*P),le_max_left _ _,?_⟩
  intro u
  have h (x : Space I) : ‖components I (displacement u) k x‖ ≤ P * Rapid.gauge u.val k :=
    (op_to_array (displacement_smooth u) k x).trans
      (mul_le_mul_of_nonneg_left (Rapid.gauge_size u.val k x k le_rfl) (Real.sqrt_nonneg _))
  apply (order_of_sup μ (isCompact_closedBall _ _) (disk_support u) h).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Rapid.gauge_nn ..)

variable [Nonempty I]

/-- Poincaré on the common support. An eight-unit translation
leaves the radius-three ball from every point of that ball. -/
lemma disk_poincare (u : Disk (Space I)) (k : ℕ) :
    orderNorm μ k (displacement u) ≤ 16 * orderNorm μ (k+1) (displacement u) := by
  let B := closedBall (0:Space I) 3
  have hB : IsCompact B := isCompact_closedBall ..
  let h := lift hB.isClosed (displacement_smooth u) (disk_support u)
  obtain ⟨v,hv⟩ := exists_norm_eq (Space I) (by norm_num : (0:ℝ) ≤ 8)
  have eq (j : ℕ) : orderNorm μ j (displacement u) = homogeneous μ hB j h :=
    orderNorm_field μ hB h j
  rw [eq,eq]
  apply (sq_le_sq₀ (apply_nonneg _ _) (mul_nonneg (by norm_num) (apply_nonneg _ _))).mp
  rw [mul_pow,homogeneous_sq,homogeneous_sq]
  apply integrate_shift μ hB v (by fun_prop) _ (by fun_prop) _ (fun _ => sq_nonneg _) (sq_nonneg _)
  · intro x hx
    have hout : x+v ∉ B := by
      intro hn
      have hu : ‖x+v‖ ≤ 3 := mem_closedBall_zero_iff.mp hn
      have ht : ‖x‖ ≤ 3 := mem_closedBall_zero_iff.mp hx
      have htri := norm_sub_le (x+v) x
      rw [add_sub_cancel_left] at htri
      linarith
    have he := ray_bound h k 0 hv.le hout
    simp only [Ray.energy,ray,mul_zero,pow_zero,one_mul] at he
    apply he.trans
    apply mul_le_mul_of_nonneg_right _ (by
      exact intervalIntegral.integral_nonneg zero_le_one (fun t ht => by positivity))
    rw [rayCost]
    have h₀ := norm_nonneg (curry I k)
    nlinarith [curry_le I k]
  · intro x hx
    simp [supported h _ _ hx]
  · exact (compact_component hB h (k+1)).comp_left (g := fun y => ‖y‖^2) (by simp)

lemma disk_total (r : ℕ) :
    ∃ P : ℝ, 1 ≤ P ∧ ∀ u : Disk (Space I), total μ r (displacement u) ≤
      P * orderNorm μ r (displacement u) := by
  induction r with
  | zero => exact ⟨1,le_rfl,fun u => by simp [total]⟩
  | succ r ih =>
    obtain ⟨P,hP,h⟩ := ih
    have hP' := zero_le_one.trans hP
    refine ⟨1+P*16,le_add_of_nonneg_right (by positivity),?_⟩
    intro u
    rw [total,Finset.sum_range_succ]
    change total μ r (displacement u) + _ ≤ _
    linarith only [h u,mul_le_mul_of_nonneg_left (disk_poincare μ u r) hP']

lemma disk_embedding {s : ℕ} (hs : Module.finrank ℝ (Space I)+2 ≤ 2*s) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : Disk (Space I)) x,
      ‖iteratedFDeriv ℝ k (displacement u) x‖ ≤ C * orderNorm μ (s+k) (displacement u) := by
  let B := closedBall (0:Space I) 3
  have hB : IsCompact B := isCompact_closedBall ..
  obtain ⟨w,hw⟩ := exists_norm_eq (Space I) (by norm_num : (0:ℝ) ≤ 8)
  let K := closedBall w 1
  have hK : IsCompact K := isCompact_closedBall w 1
  have hp : 0 < μ.real K :=
    ENNReal.toReal_pos (measure_closedBall_pos μ w zero_lt_one).ne' hK.measure_lt_top.ne
  let m := s-1
  have hm : Module.finrank ℝ (Space I) ≤ 2*m := by unfold m; omega
  let A := rayCost (curry I) 9 k m
  have ha : 0 ≤ A := rayCost_nn ..
  refine ⟨Real.sqrt (A/μ.real K),Real.sqrt_nonneg _,?_⟩
  intro u x
  let h := lift hB.isClosed (displacement_smooth u) (disk_support u)
  let j := k+(m+1)
  have hh : orderNorm μ (s+k) (displacement u) = homogeneous μ hB j h := by
    rw [show s+k = j by unfold j m; omega]
    exact orderNorm_field μ hB h j
  rw [hh]
  apply (array_to_op (displacement_smooth u) k x).trans
  change ‖h.val k x‖ ≤ _
  have hn := apply_nonneg (homogeneous μ (D := curry I) hB j) h
  by_cases hx : x ∈ B
  swap
  · rw [supported h _ _ hx,norm_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) hn
  have hc : Continuous (fun z => ‖h.val j z‖^2) := by fun_prop
  have hsup : HasCompactSupport (fun z => ‖h.val j z‖^2) :=
    (compact_component hB h j).comp_left (g := fun y => ‖y‖^2) (by simp)
  have he : μ.real K * ‖h.val k x‖^2 ≤ A * ∫ z, ‖h.val j z‖^2 ∂μ := by
    apply Ray.average μ x hm hK hc hsup (fun _ => sq_nonneg _) ha
    intro v hv
    have hvw : ‖v-w‖ ≤ 1 := by rwa [← dist_eq_norm,← mem_closedBall]
    have hv₁ : ‖v‖ ≤ 9 := by linarith [norm_sub_norm_le v w]
    have hv₂ : 7 ≤ ‖v‖ := by
      rw [norm_sub_rev] at hvw
      linarith [norm_sub_norm_le w v]
    have hout : x+v ∉ B := by
      intro hsum
      have hu : ‖x+v‖ ≤ 3 := mem_closedBall_zero_iff.mp hsum
      have ht : ‖x‖ ≤ 3 := mem_closedBall_zero_iff.mp hx
      have htri := norm_sub_le (x+v) x
      rw [add_sub_cancel_left] at htri
      linarith
    exact ray_bound h k m hv₁ hout
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hn)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity),homogeneous_sq,div_mul_eq_mul_div,
    le_div_iff₀ hp,mul_comm]
  exact he

theorem gauge_of_order {s : ℕ} (hs : Module.finrank ℝ (Space I)+2 ≤ 2*s) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ u : Disk (Space I), Rapid.gauge u.val n ≤ C * N μ s n u := by
  choose A hA ha using disk_embedding μ hs
  obtain ⟨P,hP,hp⟩ := disk_total μ (s+n)
  obtain ⟨D,hd⟩ := Finite.exists_le (fun i : Fin (n+1) => A i)
  let B := max 1 D
  have hb : 1 ≤ B := le_max_left _ _
  refine ⟨B*P,one_le_mul_of_one_le_of_one_le hb hP,?_⟩
  intro u
  apply Rapid.gauge_le
  intro x k hk
  have h₁ : A k ≤ B := (hd ⟨k,by omega⟩).trans (le_max_right _ _)
  have h₂ := (order_le_total μ (Nat.add_le_add_left hk s) (displacement u)).trans (hp u)
  rw [mul_assoc]
  exact (ha k u x).trans (mul_le_mul h₁ h₂ (order_nn ..) (zero_le_one.trans hb))

end HaefligerThurston.Factor.Concrete
