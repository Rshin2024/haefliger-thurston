import EvaluationPostTags
/-!
# Changes between the unit chart and the stage ball

The fixed dilation is an automorphism of the concrete group. On radii
between one and two the inward scaling costs only 2^r in order r and
the outward scaling costs at most two at every order.
-/
noncomputable section
namespace HaefligerThurston.Post
open Rapid
open scoped ContDiff
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {a b r : ℝ}

lemma inside_enlarge {g : Diff X} (h : Inside g.val a) (e : a ≤ b) : Inside g.val b :=
  fun x hx => h x (e.trans_lt hx)

def dilation (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (a : ℝ) (ha : 0<a) : Equiv.Perm X where
  toFun x := a • x
  invFun x := a⁻¹ • x
  left_inv _ := inv_smul_smul₀ ha.ne' _
  right_inv _ := smul_inv_smul₀ ha.ne' _

lemma dilation_inside (ha : 0 < a) (g : Equiv.Perm X) (h : Inside g r) :
    Inside (dilation X a ha * g * (dilation X a ha)⁻¹) (a*r) := by
  intro x hx
  have hv : r < ‖a⁻¹ • x‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ha),lt_inv_mul_iff₀ ha]
    exact hx
  change a • g (a⁻¹ • x) = x
  rw [h _ hv,smul_inv_smul₀ ha.ne']

def zoom (a : ℝ) (ha : 0 < a) : Diff X →* Diff X where
  toFun g := ⟨dilation X a ha * g.val * (dilation X a ha)⁻¹,by
    obtain ⟨s,hs⟩ := support g
    refine ⟨?_,?_,a*s,dilation_inside ha g.val hs⟩
    · change ContDiff ℝ ∞ (fun x => a • Rapid.act g (a⁻¹ • x))
      exact ((Rapid.smooth g).comp (contDiff_id.const_smul a⁻¹)).const_smul a
    · change ContDiff ℝ ∞ (fun x => a • Rapid.act g⁻¹ (a⁻¹ • x))
      exact ((Rapid.smooth g⁻¹).comp (contDiff_id.const_smul a⁻¹)).const_smul a⟩
  map_one' := by
    apply Subtype.ext
    change dilation X a ha * 1 * (dilation X a ha)⁻¹ = 1
    group
  map_mul' g f := by
    apply Subtype.ext
    change dilation X a ha * (g.val*f.val) * (dilation X a ha)⁻¹ =
      dilation X a ha * g.val * (dilation X a ha)⁻¹ *
      (dilation X a ha * f.val * (dilation X a ha)⁻¹)
    group

lemma zoom_act (ha : 0 < a) (g : Diff X) (x : X) :
    Rapid.act (zoom a ha g) x = a • Rapid.act g (a⁻¹ • x) := rfl

lemma zoom_move (ha : 0 < a) (g : Diff X) :
    move (zoom a ha g) = a • (fun x => move g (a⁻¹ • x)) := by
  funext x
  change a • Rapid.act g (a⁻¹ • x) - x = a • (Rapid.act g (a⁻¹ • x) - a⁻¹ • x)
  rw [smul_sub,smul_inv_smul₀ ha.ne']

lemma zoom_back (ha : 0 < a) (g : Diff X) :
    zoom a ha (zoom a⁻¹ (inv_pos.mpr ha) g) = g := by
  apply Subtype.ext
  apply Equiv.ext
  intro x
  change Rapid.act (zoom a ha (zoom a⁻¹ (inv_pos.mpr ha) g)) x = Rapid.act g x
  rw [zoom_act,zoom_act,inv_inv,smul_inv_smul₀ ha.ne',smul_inv_smul₀ ha.ne']

lemma zoom_inside (ha : 0 < a) {g : Diff X} (h : Inside g.val r) :
    Inside (zoom a ha g).val (a*r) := dilation_inside _ _ h

lemma zoom_size (ha : 0 < a) (g : Diff X) (x : X) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (move (zoom a ha g)) x‖ =
      a * ((a⁻¹)^r * ‖iteratedFDeriv ℝ r (move g) (a⁻¹ • x)‖) := by
  have he : ContDiff ℝ r (fun y => move g (a⁻¹ • y)) :=
    ((smooth_move g).comp (contDiff_id.const_smul _)).of_le (by simp)
  rw [zoom_move,iteratedFDeriv_const_smul_apply he.contDiffAt,
    iteratedFDeriv_comp_const_smul _ ((smooth_move g).of_le (by simp)),norm_smul,
    norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ha,
    abs_of_pos (pow_pos (inv_pos.mpr ha) _)]

variable [ProperSpace X]

lemma zoom_out (ha : 1 ≤ a) (hb : a ≤ 2) (g : Diff X) (r : ℕ) :
    gauge (zoom a (zero_lt_one.trans_le ha) g) r ≤ 2 * gauge g r := by
  have h₀ := zero_lt_one.trans_le ha
  apply gauge_le;intro x k hk
  rw [zoom_size]
  exact mul_le_mul hb ((mul_le_of_le_one_left (norm_nonneg _)
    (pow_le_one₀ (inv_pos.mpr h₀).le ((inv_le_one₀ h₀).mpr ha))).trans (gauge_size g r _ k hk))
    (by positivity) (by norm_num)

lemma zoom_in (ha : 1 ≤ a) (hb : a ≤ 2) (g : Diff X) (r : ℕ) :
    gauge (zoom a⁻¹ (inv_pos.mpr (zero_lt_one.trans_le ha)) g) r ≤ 2^r * gauge g r := by
  have h₀ := zero_lt_one.trans_le ha
  apply gauge_le;intro x k hk
  rw [zoom_size,inv_inv]
  apply (mul_le_of_le_one_left (by positivity) ((inv_le_one₀ h₀).mpr ha)).trans
  exact mul_le_mul ((pow_le_pow_left₀ h₀.le hb k).trans (pow_le_pow_right₀ (by norm_num) hk))
    (gauge_size g r _ k hk) (norm_nonneg _) (by positivity)

end HaefligerThurston.Post
