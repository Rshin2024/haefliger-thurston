import CollarScale
import RapidLinear

/-!
# Uniform collar charts for varying input radius

The core radius r may vary in [1,2]. A product is reduced to radius
one, factored there, compressed with width β/2 and enlarged back. The
enlargement together with compression is a single group automorphism.
-/

noncomputable section
namespace HaefligerThurston.Collar
open Rapid Set Metric Summation

section Scalar
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def enlarge (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : Radius) :
    Diff E ≃* Diff E := linearChange (zoom E r)

def shrink (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : Radius) :
    Diff E ≃* Diff E := linearChange (zoom E r).symm

lemma restore (r : Radius) (g : Diff E) : enlarge E r (shrink E r g) = g :=
  (enlarge E r).apply_symm_apply g

lemma shrink_inside (r : Radius) {g : Diff E} (h : Inside g.val r.val) :
    Inside (shrink E r g).val 1 := by
  apply linear_inside _ _ h
  intro x hx
  exact mem_closedBall_zero_iff.mpr (back_inside r (mem_closedBall_zero_iff.mp hx))

lemma enlarge_inside (r : Radius) {g : Diff E} {R : ℝ} (h : Inside g.val R) :
    Inside (enlarge E r g).val (r.val*R) := by
  apply linear_inside _ _ h
  intro x hx
  exact mem_closedBall_zero_iff.mpr ((zoom_norm r x).le.trans
    (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) (radius_strict r).le))

lemma restore_inside (r : Radius) (b : Param) {g : Diff E}
    (h : Inside g.val (1+(half b).val)) : Inside (enlarge E r g).val (r.val+b.val) :=
  fun x hx => enlarge_inside r h x ((half_add r b).trans_lt hx)

lemma enlarge_cost (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : Radius) (n : ℕ) :
    linearCost (zoom E r) n ≤ 2*2^n := by
  rw [linearCost]
  exact mul_le_mul (zoom_le _ _) (pow_le_pow_left₀ (by positivity)
    (by linarith [back_le E r]) _) (by positivity) (by norm_num)

lemma shrink_cost (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (r : Radius) (n : ℕ) :
    linearCost (zoom E r).symm n ≤ 3^n := by
  rw [linearCost,ContinuousLinearEquiv.symm_symm]
  exact (mul_le_of_le_one_left (by positivity) (back_le E r)).trans
    (pow_le_pow_left₀ (by positivity) (by linarith [zoom_le E r]) _)

variable [ProperSpace E]

lemma enlarge_gauge (r : Radius) (g : Diff E) (n : ℕ) :
    gauge (enlarge E r g) n ≤ 2*2^n * gauge g n :=
  (linear_gauge (zoom E r) g n).trans
    (mul_le_mul_of_nonneg_right (enlarge_cost E r n) (gauge_nn _ _))

lemma shrink_gauge (r : Radius) (g : Diff E) (n : ℕ) :
    gauge (shrink E r g) n ≤ 3^n * gauge g n :=
  (linear_gauge (zoom E r).symm g n).trans
    (mul_le_mul_of_nonneg_right (shrink_cost E r n) (gauge_nn _ _))

end Scalar

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C : ℝ} (hC : 2 ≤ C) (r : Radius) (b : Param)

def resized (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hC : 2 ≤ C) (r : Radius) (b : Param) : Diff E :=
  enlarge E r (squeeze E hC (half b))

lemma resized_support : Inside (resized E hC r b).val (2*(C+1)) := by
  intro x hx
  apply enlarge_inside r (support hC (half b)) x
  exact (mul_le_mul_of_nonneg_right (radius_le r) (by linarith : 0 ≤ C+1)).trans_lt hx

lemma resized_fixes {x : E} (hx : ‖x‖ ≤ r.val) :
    act (resized E hC r b) x = x := by
  change zoom E r (act (squeeze E hC (half b)) ((zoom E r).symm x)) = x
  rw [fixes hC _ (back_inside r hx),ContinuousLinearEquiv.apply_symm_apply]

lemma resized_image {x : E} (hx : ‖x‖ ≤ r.val*C) :
    ‖act (resized E hC r b) x‖ < r.val+b.val := by
  have e : ‖(zoom E r).symm x‖ ≤ C := by rwa [back_norm,inv_mul_le_iff₀ (radius_strict r)]
  change ‖zoom E r (act (squeeze E hC (half b)) ((zoom E r).symm x))‖ < _
  rw [zoom_norm]
  exact (mul_lt_mul_of_pos_left (image hC _ e) (radius_strict _)).trans_le (half_add _ _)

lemma resized_conj {g : Diff E} (h : Inside g.val r.val) :
    resized E hC r b * g * (resized E hC r b)⁻¹ = g := by
  have e := congrArg (enlarge E r) (conj_fixed hC (half b) (shrink_inside r h))
  rwa [map_mul,map_mul,map_inv,restore] at e

lemma resized_conj_support {g : Diff E} (h : Inside g.val (r.val*C)) :
    Inside (resized E hC r b * g * (resized E hC r b)⁻¹).val (r.val+b.val) := by
  intro x hx
  let k := resized E hC r b
  have e : r.val*C < ‖act k⁻¹ x‖ := by
    by_contra! he
    have u := resized_image hC r b he
    change ‖k • (k⁻¹ • x)‖ < _ at u
    rw [smul_inv_smul] at u
    exact lt_asymm hx u
  change k • (g • (k⁻¹ • x)) = x
  rw [show g • (k⁻¹ • x) = k⁻¹ • x from h _ e,smul_inv_smul]

/-- A single map to apply to every entry of a unit-scale factorization. -/
def returnMap (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hC : 2 ≤ C) (r : Radius) (b : Param) : Diff E ≃* Diff E :=
  (MulAut.conj (squeeze E hC (half b))).trans (enlarge E r)

lemma return_apply (g : Diff E) : returnMap E hC r b g =
    enlarge E r (squeeze E hC (half b) * g * (squeeze E hC (half b))⁻¹) := rfl

lemma return_support {g : Diff E} (h : Inside g.val C) :
    Inside (returnMap E hC r b g).val (r.val+b.val) :=
  restore_inside r b (conj_support hC (half b) h)

lemma return_target {g : Diff E} (h : Inside g.val r.val) :
    returnMap E hC r b (shrink E r g) = g := by
  rw [return_apply,conj_fixed hC (half b) (shrink_inside r h),restore]

theorem return_word {g : Diff E} (w : Word (Diff E)) (hg : Inside g.val r.val)
    (hv : val w = shrink E r g) (hp : ∀ p ∈ w, Inside p.1.val C ∧ Inside p.2.val C) :
    let v := onWord (returnMap E hC r b) w
    v.length = w.length ∧ val v = g ∧
      ∀ p ∈ v, Inside p.1.val (r.val+b.val) ∧ Inside p.2.val (r.val+b.val) := by
  dsimp only
  refine ⟨List.length_map _,?_,?_⟩
  · exact (val_map (returnMap E hC r b).toMonoidHom w).trans
      ((congrArg _ hv).trans (return_target hC r b hg))
  · intro p hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    exact ⟨return_support hC r b (hp q hq).1,return_support hC r b (hp q hq).2⟩

theorem resized_polynomial (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [ProperSpace E] (hC : 2 ≤ C) (n : ℕ) :
    ∃ K : ℝ, ∃ d : ℕ, 1 ≤ K ∧ ∀ r : Radius, ∀ b : Param,
      gauge (resized E hC r b) n ≤ K*b.val⁻¹^d ∧
      gauge (resized E hC r b)⁻¹ n ≤ K*b.val⁻¹^d := by
  obtain ⟨K,d,hK,h⟩ := polynomial E hC n
  refine ⟨2*2^n*(K*2^d),d,one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num)))
    (one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ (by norm_num))),?_⟩
  intro r b
  have aux (g : Diff E) (hg : gauge g n ≤ K*(half b).val⁻¹^d) :
      gauge (enlarge E r g) n ≤ 2*2^n*(K*2^d)*b.val⁻¹^d := by
    rw [half_power] at hg
    apply (enlarge_gauge r g n).trans
    apply (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ (2:ℝ)*2^n)).trans
    exact le_of_eq (by ring)
  rw [resized,← map_inv]
  exact ⟨aux _ (h _).1,aux _ (h _).2⟩

end HaefligerThurston.Collar
