import FactorLowSup

/-!
# Fixed-order estimates on the explicit error terms in uniform norm

The lower derivatives of the inner map are bounded by M. This gives a
direct pointwise estimate on each discarded term. The constants here
are used only through the finite starting order.
-/

noncomputable section
namespace HaefligerThurston.Factor.Geometry.Data
open MeasureTheory Set Metric Coordinates Partitions
open scoped ContDiff

variable {I : Type*} [Fintype I] [DecidableEq I]
  {r : ℕ} {M U E : ℝ}

def Bdd (T : Space I → Space I) (r : ℕ) (M : ℝ) :=
  ∀ j : ℕ, 1 ≤ j → j < r → ∀ x, ‖iteratedFDeriv ℝ j T x‖ ≤ M

def lowCost (r : ℕ) (M U : ℝ) :=
  (U + 1 + (Fintype.card (OrderedFinpartition r):ℝ)*U) * M^r

omit [DecidableEq I] in
lemma low_chain {T : Space I ≃ₜ Space I} {f : Space I → Space I} (hr : 1 < r)
    (hf : ContDiff ℝ ∞ f) (ht : ContDiff ℝ ∞ (⇑T))
    (hM : 1 ≤ M) (hU : 0 ≤ U) (hE : 0 ≤ E)
    (h : Bdd (⇑T) r M) (hh : ∀ j ≤ r, ∀ y, ‖iteratedFDeriv ℝ j f y‖ ≤ U*E)
    {v : Fin r → Space I} (hv : ∀ i, ‖v i‖ ≤ 1) (x : Space I) :
    ‖err f T v x‖ ≤ (Fintype.card (OrderedFinpartition r):ℝ)*U*M^r*E := by
  have hm := zero_le_one.trans hM
  have hterm (c : OrderedFinpartition r) (hc : c ∈ middle hr) : ‖term f T x v c‖ ≤ U*E*M^r := by
    obtain ⟨_,_,hord⟩ := middle_orders hc
    apply ((iteratedFDeriv ℝ c.length f (T x)).le_opNorm
      (fun i => iteratedFDeriv ℝ (c.partSize i) T x (v ∘ c.emb i))).trans
    apply mul_le_mul (hh _ c.length_le _) _ (by positivity) (by positivity)
    have he (i : Fin c.length) :
        ‖iteratedFDeriv ℝ (c.partSize i) T x (v ∘ c.emb i)‖ ≤ M :=
      (inner_direction _ _ _ (fun j => hv _)).trans
        (h _ (c.partSize_pos i) (by have := hord i; omega) x)
    apply (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => he i)).trans
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
    exact pow_le_pow_right₀ hM c.length_le
  rw [err_sum hr hf ht]
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum hterm).trans
  rw [Finset.sum_const,nsmul_eq_mul]
  have hc : ((middle hr).card:ℝ) ≤ Fintype.card (OrderedFinpartition r) :=
    by exact_mod_cast (Finset.card_le_univ (middle hr))
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

lemma low_combined {T : Space I ≃ₜ Space I} {g : Space I → Space I} {ψ : Space I → ℝ}
    (hr : 1 < r) (hg : ContDiff ℝ ∞ g) (hψ : ContDiff ℝ ∞ ψ)
    (ht : ContDiff ℝ ∞ (⇑T)) (hM : 1 ≤ M) (hU : 0 ≤ U) (hE : 0 ≤ E)
    (h : Bdd (⇑T) r M) (h1 : ∀ x, |ψ x| ≤ 1) (h0 : SmallJet r g E)
    (hh : ∀ j ≤ r, ∀ y, ‖iteratedFDeriv ℝ j (ψ • g) y‖ ≤ U*E)
    (x : Space I) :
    ‖cutArray ψ g T r x + errorArray (ψ • g) T r x‖ ≤
      Real.sqrt (Fintype.card (Fin r → I)) * (lowCost r M U * E) := by
  have hm := zero_le_one.trans hM
  have hl : 0 ≤ lowCost r M U := by unfold lowCost; positivity
  apply array_le (mul_nonneg hl hE)
  intro t
  let v := axes t
  let w := fun j => fderiv ℝ T x (v j)
  have hv (i) : ‖v i‖ ≤ 1 := (axes_norm ..).le
  have hder : ‖fderiv ℝ T x‖ ≤ M := by
    simpa only [norm_iteratedFDeriv_one] using h 1 le_rfl hr x
  have hw (j) : ‖w j‖ ≤ M :=
    ((fderiv ℝ T x).le_of_opNorm_le_of_le hder (hv j)).trans_eq (mul_one _)
  have hp : ∏ i, ‖w i‖ ≤ M^r := by
    simpa using Finset.prod_le_prod (s := Finset.univ) (fun i _ => norm_nonneg (w i))
      (fun i _ => hw i)
  have hf : ContDiff ℝ ∞ (ψ • g) := hψ.smul hg
  have hch := low_chain hr hf ht hM hU hE h hh hv x
  have h2 : ‖cutoffError ψ g (T x) w‖ ≤ (U+1)*M^r*E := by
    unfold cutoffError
    apply (norm_sub_le ..).trans
    rw [norm_smul,Real.norm_eq_abs]
    have hb := ContinuousMultilinearMap.le_of_opNorm_le (hh r le_rfl (T x)) w
    have hg' := ContinuousMultilinearMap.le_of_opNorm_le
      ((array_to_op hg r (T x)).trans (h0 r le_rfl _)) w
    have hu := mul_le_of_le_one_left (norm_nonneg (iteratedFDeriv ℝ r g (T x) w))
      (h1 (T x))
    linarith only [hu,hb,hg',mul_le_mul_of_nonneg_left hp (mul_nonneg hU hE),
      mul_le_mul_of_nonneg_left hp hE]
  change ‖cutoffError ψ g (T x) w + err (ψ • g) T v x‖ ≤ _
  exact (norm_add_le ..).trans ((add_le_add h2 hch).trans_eq (by unfold lowCost; ring))

end HaefligerThurston.Factor.Geometry.Data
