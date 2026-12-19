import CollarBounds

/-!
# Reciprocal and inverse estimates for scalar profiles

Use the first derivative formula for an inverse followed by induction
on order. The numerator never requires the inverse derivative being
estimated.
-/

noncomputable section
namespace HaefligerThurston.Collar
open Rapid Set Filter Topology Real
open scoped ContDiff

variable {C : ℝ} {s : Set ℝ} {n : ℕ} {f : Param → ℝ → ℝ}

lemma scalar_smooth_deriv {g : ℝ → ℝ} (h : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (deriv g) := by
  apply ContDiff.deriv'
  exact h.of_le (by simp)

lemma norm_next (g : ℝ → ℝ) (x : ℝ) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (deriv g) x‖ = ‖iteratedFDeriv ℝ (i+1) g x‖ := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,norm_iteratedFDeriv_eq_norm_iteratedDeriv,
    iteratedDeriv_succ']

namespace Jets

lemma zero (hf : ∀ b, ContDiff ℝ ∞ (f b)) (p : Budget)
    (h : ∀ b, ∀ x ∈ s, ‖f b x‖ ≤ p.val b) : Jets s 0 f := by
  refine ⟨hf,p,?_⟩
  intro b x hx i hi
  rw [show i=0 by omega,norm_iteratedFDeriv_zero]
  exact h b x hx

lemma down (h : Jets s (n+1) f) : Jets s n (fun b => deriv (f b)) := by
  obtain ⟨c,hc⟩ := h.cost
  refine ⟨fun b => scalar_smooth_deriv (h.smooth b),c,?_⟩
  intro b x hx i hi
  rw [norm_next]
  exact hc b x hx _ (by omega)

lemma up (h : Jets s 0 f) (k : Jets s n (fun b => deriv (f b))) :
    Jets s (n+1) f := by
  obtain ⟨c,hc⟩ := h.cost
  obtain ⟨d,hd⟩ := k.cost
  refine ⟨h.smooth,c.sum d,?_⟩
  intro b x hx i hi
  apply le_trans _ (c.sum_le d b)
  cases i with
  | zero => exact (hc b x hx _ le_rfl).trans (le_add_of_nonneg_right (d.nn b))
  | succ i =>
    rw [← norm_next]
    exact (hd b x hx i (by omega)).trans (le_add_of_nonneg_left (c.nn b))

lemma reciprocal (h : Jets s n f) (ne : ∀ b x, f b x ≠ 0) (p : Budget)
    (e : ∀ b, ∀ x ∈ s, ‖(f b x)⁻¹‖ ≤ p.val b) :
    Jets s n (fun b x => (f b x)⁻¹) := by
  have h₀ : Jets s 0 (fun b x => (f b x)⁻¹) :=
    zero (fun b => (h.smooth b).inv (ne b)) p e
  induction n with
  | zero => exact h₀
  | succ n ih =>
    have v := ih (h.lower (Nat.le_succ _))
    apply h₀.up
    have he : (fun b => deriv (fun x => (f b x)⁻¹)) =
        (fun b x => -deriv (f b) x * (f b x)⁻¹ * (f b x)⁻¹) := by
      funext b x
      have u := (((h.smooth b).differentiable (by simp) x).hasDerivAt.inv (ne b x)).deriv
      change deriv (f b)⁻¹ x = _
      rw [u,div_eq_mul_inv,pow_two,mul_inv_rev,mul_assoc]
    rw [he]
    exact (h.down.neg.mul v).mul v

end Jets

lemma transition_global (n : ℕ) :
    Jets univ n (fun _ => smoothTransition) := by
  have hd : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  obtain ⟨c,hc⟩ := (Jets.fixed (Icc (0:ℝ) 1) isCompact_Icc hd n).cost
  refine ⟨fun _ => hd,c,?_⟩
  intro b x _
  by_cases hx : x ∈ Icc (0:ℝ) 1
  · exact hc b x hx
  have e : smoothTransition =ᶠ[𝓝 x] (fun _ => smoothTransition x) := by
    rcases not_and_or.mp hx with h|h
    · have a := lt_of_not_ge h
      filter_upwards [gt_mem_nhds a] with y hy
      rw [smoothTransition.zero_of_nonpos hy.le,smoothTransition.zero_of_nonpos a.le]
    · have a := lt_of_not_ge h
      filter_upwards [lt_mem_nhds a] with y hy
      rw [smoothTransition.one_of_one_le hy.le,smoothTransition.one_of_one_le a.le]
  intro i _
  cases i with
  | zero =>
    rw [norm_iteratedFDeriv_zero,Real.norm_of_nonneg (smoothTransition.nonneg _)]
    exact (smoothTransition.le_one x).trans (c.one b)
  | succ i =>
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ e _).eq_of_nhds,
      iteratedFDeriv_const_of_ne (by omega : i+1 ≠ 0),Pi.zero_apply,norm_zero]
    exact c.nn b

abbrev segment (C : ℝ) := Icc (0:ℝ) (C+1)

lemma profile_bounds (hC : 2 ≤ C) (n : ℕ) : Jets (segment C) n (profile C) := by
  have t : Jets (segment C) n (fun _ x => x) := Jets.fixed _ isCompact_Icc contDiff_id n
  have u : Jets (segment C) n (fun _ _ => (1:ℝ)) :=
    Jets.fixed _ isCompact_Icc contDiff_const _
  have q : Jets (segment C) n (fun b _ => slope C b) := by
    apply Jets.scalar (Budget.constant 1)
    intro b
    rw [Real.norm_of_nonneg (slope_pos hC b).le]
    exact (slope_le hC b).trans (Budget.constant_le _ _)
  have r : Jets (segment C) n (fun b _ => target b) := by
    apply Jets.scalar (Budget.constant C)
    intro b
    have p := b.property.1
    rw [Real.norm_of_nonneg (by unfold target;linarith : 0 ≤ target b)]
    exact (target_le hC b).trans (Budget.constant_le _ _)
  have k : Jets (segment C) n (fun b _ => 2*b.val⁻¹) := by
    apply Jets.scalar ⟨2,1,by norm_num⟩
    intro b
    have p := b.property.1
    rw [Real.norm_of_nonneg (by positivity),Budget.val,pow_one]
  have a : Jets (segment C) n rise :=
    (transition_global n).comp (k.mul (t.sub u)) (fun _ _ _ => mem_univ _)
  have v : Jets (segment C) n (fun _ x => smoothTransition (C+1-x)) :=
    Jets.fixed _ isCompact_Icc (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)) _
  exact (q.mul t).add ((u.sub q).mul (t.add ((a.mul v).mul (r.sub t))))

lemma back_maps (hC : 2 ≤ C) (b : Param) : MapsTo (back hC b) (segment C) (segment C) := by
  intro x hx
  constructor
  · exact (back_inner hC b (by norm_num : (0:ℝ) ≤ 1)).symm.le.trans
      ((back_strict hC b).monotone hx.1)
  · exact ((back_strict hC b).monotone hx.2).trans (back_outer hC b le_rfl).le

lemma back_bounds (hC : 2 ≤ C) (n : ℕ) : Jets (segment C) n (back hC) := by
  have h₀ : Jets (segment C) 0 (back hC) := by
    apply Jets.zero (back_smooth hC) (Budget.constant (C+1))
    intro b x hx
    have e := back_maps hC b hx
    rw [Real.norm_of_nonneg e.1]
    exact e.2.trans (Budget.constant_le _ _)
  induction n with
  | zero => exact h₀
  | succ n ih =>
    apply h₀.up
    have eq : (fun b => deriv (back hC b)) =
        (fun b x => (deriv (profile C b) (back hC b x))⁻¹) := funext (back_deriv hC)
    rw [eq]
    apply ((profile_bounds hC (n+1)).down.comp ih (back_maps hC)).reciprocal
      (fun b _ => profile_deriv hC b _) ⟨2*C,1,by linarith⟩
    intro b x _
    have hd := slope_bound hC b (back hC b x)
    have hp := slope_pos hC b
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hp.le.trans hd))]
    apply (inv_anti₀ hp hd).trans
    rw [slope,inv_div,Budget.val,pow_one,div_eq_mul_inv]

end HaefligerThurston.Collar
