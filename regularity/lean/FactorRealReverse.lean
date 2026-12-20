import FactorRealPatches

/-!
# Smooth inverse displacements at fixed orders

The first derivative bound on the forward displacement is the only
smallness threshold. The constants in the estimates may depend on
the order. The result applies to all the cumulative and affine maps.
-/

noncomputable section
namespace HaefligerThurston.Factor.Coordinates
open MeasureTheory Set Metric Partitions Geometry Geometry.Data
open scoped ContDiff NNReal

variable {I : Type*} [Fintype I] [DecidableEq I]
  {f : Space I → Space I} {T : Space I ≃ₜ Space I}
  {r q : ℕ} {M V E : ℝ}

def invMove (T : Space I ≃ₜ Space I) : Space I → Space I := ⇑T.symm - id

structure SmallMap (T : Space I ≃ₜ Space I) (f : Space I → Space I) : Prop where
  value : ∀ x, T x = x + f x
  smooth : ContDiff ℝ ∞ f
  inverse : ContDiff ℝ ∞ (⇑T.symm)
  half : ∀ x, ‖fderiv ℝ f x‖ ≤ 1/2

lemma components_neg (hf : ContDiff ℝ ∞ f) (r : ℕ) :
    components I (-f) r = -components I f r := by
  have h : ContDiff ℝ ∞ (-f) := hf.neg
  funext x
  rw [components_eq h,components_eq hf,Function.comp_apply,Pi.neg_apply,Function.comp_apply,
    iteratedFDeriv_neg,Pi.neg_apply,map_neg]

lemma order_neg (μ : Measure (Space I)) (hf : ContDiff ℝ ∞ f) (r : ℕ) :
    orderNorm μ r (-f) = orderNorm μ r f := by
  simp only [orderNorm,components_neg hf,Pi.neg_apply,norm_neg]

def reverseCost (I : Type*) [Fintype I] (r : ℕ) (M : ℝ) : ℝ :=
  let L := Real.sqrt (Fintype.card (Fin r → I))
  2*(M^r * L + L * Fintype.card (OrderedFinpartition r) * M^r)

omit [DecidableEq I] in
lemma reverseCost_nn (r : ℕ) (hM : 0 ≤ M) : 0 ≤ reverseCost I r M := by
  unfold reverseCost; dsimp only; positivity

def reverseLimit (I : Type*) [Fintype I] (V : ℝ) : ℕ → ℝ
  | 0 => 2
  | j+1 => max (reverseLimit I V j) (reverseCost I (j+1) (reverseLimit I V j) * V)

omit [DecidableEq I] in
lemma reverseLimit_ge (V : ℝ) (r : ℕ) : 2 ≤ reverseLimit I V r := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact ih.trans (le_max_left _ _)

namespace SmallMap

variable (h : SmallMap T f)
include h

omit [DecidableEq I] in
lemma forward : ContDiff ℝ ∞ (⇑T) := by
  rw [show ⇑T = id + f from funext h.value]
  exact contDiff_id.add h.smooth

omit [DecidableEq I] in
lemma inv_smooth : ContDiff ℝ ∞ (invMove T) := h.inverse.sub contDiff_id

omit [DecidableEq I] in
lemma inv_eq : invMove T = -(f ∘ T.symm) := by
  funext x
  have e := h.value (T.symm x)
  rw [Homeomorph.apply_symm_apply] at e
  rw [invMove,Pi.sub_apply,id_eq,Pi.neg_apply,Function.comp_apply]
  calc
    _ = T.symm x - (T.symm x + f (T.symm x)) := congrArg (fun z => T.symm x - z) e
    _ = _ := by abel

omit [DecidableEq I] in
lemma speeds (x : Space I) :
    ‖fderiv ℝ T x‖ ≤ 2 ∧ ‖fderiv ℝ T.symm x‖ ≤ 2 := by
  have hl := lipschitzWith_of_nnnorm_fderiv_le (C := ⟨1/2,by norm_num⟩)
    (h.smooth.differentiable (by simp)) (fun x => (NNReal.coe_le_coe).mp (h.half x))
  have he := Lip.perturb (by norm_num : (0:ℝ) ≤ 1/2) le_rfl h.value
    ⟨by norm_num,hl.dist_le_mul⟩
  norm_num at he
  exact ⟨he.1.deriv x,he.2.deriv x⟩

omit [DecidableEq I] in
lemma inv_top (d : ℕ) (hd : 2 ≤ d) (x : Space I) :
    iteratedFDeriv ℝ d T.symm x = iteratedFDeriv ℝ d (invMove T) x := by
  have he : ⇑T.symm = id + invMove T := by unfold invMove; abel
  ext v
  conv => lhs; rw [he,add_top contDiff_id h.inv_smooth,id_zero hd,zero_add]

omit [DecidableEq I] in
lemma inv_vanishes {R : ℝ} (hs : ∀ x, R < ‖x‖ → f x = 0)
    (x : Space I) (hx : R < ‖x‖) : invMove T x = 0 := by
  have he : T x = x := by rw [h.value,hs x hx,add_zero]
  apply sub_eq_zero.mpr
  change T.symm x = x
  rw [← he,T.symm_apply_apply,he]

omit [DecidableEq I] in
lemma reverse_change (hs : WithinTwo f) : Change 2 T.symm (invMove T) where
  value x := by change T.symm x = x + (T.symm x - x); abel
  smooth := h.inv_smooth
  inverse := h.forward
  inside := h.inv_vanishes hs
  speed x := (h.speeds x).2
  back x := (h.speeds x).1

omit [DecidableEq I] in
lemma change (hs : WithinTwo f) : Change 2 T f where
  value := h.value
  smooth := h.smooth
  inverse := h.inverse
  inside := hs
  speed x := (h.speeds x).1
  back x := (h.speeds x).2

lemma reverse_point (hr : 2 ≤ r) (hM : 1 ≤ M) (he : 0 ≤ E)
    (hT : Bdd (⇑T.symm) r M)
    (hf : ∀ j ≤ r, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ E) (x : Space I) :
    ‖components I (invMove T) r x‖ ≤ reverseCost I r M * E := by
  have hm := zero_le_one.trans hM
  let L := Real.sqrt (Fintype.card (Fin r → I))
  have hd (z : Space I) : ‖fderiv ℝ T.symm z‖ ≤ M := by
    simpa only [norm_iteratedFDeriv_one] using hT 1 le_rfl hr z
  have hest := composition_point h.smooth h.inverse h.inv_smooth (h.inv_top r hr) h.half hd x
  have hy : ‖components I (invMove T) r x‖ = ‖components I (f ∘ T.symm) r x‖ := by
    rw [h.inv_eq,components_neg (h.smooth.comp h.inverse),Pi.neg_apply,norm_neg]
  rw [← hy] at hest
  have htop := (op_to_array h.smooth r (T.symm x)).trans
    (mul_le_mul_of_nonneg_left (hf r le_rfl _) (Real.sqrt_nonneg _))
  have herr : ‖errorArray f T.symm r x‖ ≤
      L * ((Fintype.card (OrderedFinpartition r):ℝ) * 1 * M^r * E) := by
    apply array_le (by positivity)
    intro t
    exact low_chain hr h.smooth h.inverse hM zero_le_one he hT
      (fun j hj y => by rw [one_mul]; exact hf j hj y) (fun i => (axes_norm t i).le) x
  unfold L at herr
  unfold reverseCost
  dsimp only
  linarith only [hest,mul_le_mul_of_nonneg_left htop (pow_nonneg hm r),herr]

lemma reverse_bdd (hV : 0 ≤ V) (he : 0 ≤ E) (he' : E ≤ 1)
    (hf : ∀ j ≤ q, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ V*E)
    (r : ℕ) (hr : r ≤ q) : Bdd (⇑T.symm) (r+1) (reverseLimit I V r) := by
  induction r with
  | zero => intro j hj hj'; omega
  | succ r ih =>
    intro j hj hj' x
    have hp := ih (by omega)
    by_cases hlt : j < r+1
    · exact (hp j hj hlt x).trans (le_max_left _ _)
    have e : j = r+1 := by omega
    subst j
    by_cases hz : r = 0
    · subst r
      rw [norm_iteratedFDeriv_one]
      exact (h.speeds x).2.trans (reverseLimit_ge _ _)
    have hm : 1 ≤ reverseLimit I V r := (by norm_num : (1:ℝ) ≤ 2).trans (reverseLimit_ge _ _)
    rw [h.inv_top _ (by omega)]
    apply (array_to_op h.inv_smooth _ x).trans
    apply (h.reverse_point (by omega : 2 ≤ r+1) hm (mul_nonneg hV he)
      hp (fun j hj => hf j (hj.trans hr)) x).trans
    rw [← mul_assoc]
    exact (mul_le_of_le_one_right (mul_nonneg
      (reverseCost_nn _ (zero_le_one.trans hm)) hV) he').trans (le_max_right _ _)

lemma reverse_uniform (hr : 2 ≤ r) (hV : 0 ≤ V) (he : 0 ≤ E) (he' : E ≤ 1)
    (hf : ∀ j ≤ r, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ V*E) (x : Space I) :
    ‖components I (invMove T) r x‖ ≤ reverseCost I r (reverseLimit I V r) * V * E := by
  have ht := h.reverse_bdd hV he he' hf r le_rfl
  have hm : 1 ≤ reverseLimit I V r := (by norm_num : (1:ℝ) ≤ 2).trans (reverseLimit_ge _ _)
  rw [mul_assoc]
  exact h.reverse_point hr hm (mul_nonneg hV he) (fun j hj hj' => ht j hj (by omega)) hf x

end SmallMap
end HaefligerThurston.Factor.Coordinates
