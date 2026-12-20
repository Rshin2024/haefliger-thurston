import FourierTowerReverse
/-!
# Spatial scaling in the differentiated inverse formula

The weight on a derivative of order j is H^(j-1). The sum of the
exponents in each non-extreme partition is exactly r-1. Consequently
the first-derivative condition on the forward map is independent of r.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Rescale
open Factor Factor.Coordinates Factor.Partitions Factor.Geometry Factor.Geometry.Data
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]
  {f : Space I → Space I} {T : Space I ≃ₜ Space I} {r n : ℕ} {M V H : ℝ}

def Weight (f : Space I → Space I) (n : ℕ) (H M : ℝ) :=
  ∀ j, 1≤j → j<n → ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ M*H^(j-1)

omit [DecidableEq I] in
lemma lower (hr : 1 < r) (hf : ContDiff ℝ ∞ f) (ht : ContDiff ℝ ∞ (⇑T))
    (hM : 1≤M) (hH : 0≤H) (hV : 0≤V)
    (h : Weight (⇑T) r H M) (hh : Weight f (r+1) H V)
    {v : Fin r → Space I} (hv : ∀ i, ‖v i‖ ≤ 1) (x : Space I) :
    ‖err f T v x‖ ≤ Fintype.card (OrderedFinpartition r)*M^r*(V*H^(r-1)) := by
  have hm := zero_le_one.trans hM
  have hterm (c : OrderedFinpartition r) (hc : c ∈ middle hr) :
      ‖term f T x v c‖ ≤ M^r*(V*H^(r-1)) := by
    obtain ⟨hl,_,hord⟩ := middle_orders hc
    apply ((iteratedFDeriv ℝ c.length f (T x)).le_opNorm
      (fun i => iteratedFDeriv ℝ (c.partSize i) T x (v ∘ c.emb i))).trans
    have he (i : Fin c.length) :
        ‖iteratedFDeriv ℝ (c.partSize i) T x (v ∘ c.emb i)‖ ≤ M*H^(c.partSize i-1) :=
      (inner_direction _ _ _ (fun j => hv _)).trans
        (h _ (c.partSize_pos i) (by have := hord i;omega) x)
    apply (mul_le_mul (hh _ (by omega) (Nat.lt_succ_of_le c.length_le) _)
      (Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => he i))
      (by positivity) (by positivity)).trans
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.prod_pow_eq_pow_sum]
    have e : c.length-1+(∑ i, (c.partSize i-1)) = r-1 := by
      have := Factor.Partitions.drop c;omega
    apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM c.length_le)
      (by positivity : 0 ≤ V*H^(r-1)))
    exact le_of_eq (by rw [←e,pow_add];ring)
  rw [err_sum hr hf ht]
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum hterm).trans
  rw [Finset.sum_const,nsmul_eq_mul,mul_assoc (Fintype.card (OrderedFinpartition r):ℝ)]
  have hc : ((middle hr).card:ℝ) ≤ Fintype.card (OrderedFinpartition r) :=
    by exact_mod_cast (Finset.card_le_univ (middle hr))
  exact mul_le_mul_of_nonneg_right hc (by positivity)

lemma point (a : SmallMap T f) (hr : 2≤r) (hM : 1≤M) (hH : 0≤H) (hV : 0≤V)
    (h : Weight (⇑T.symm) r H M) (hh : Weight f (r+1) H V) (x : Space I) :
    ‖components I (invMove T) r x‖ ≤ reverseCost I r M * (V*H^(r-1)) := by
  have hm := zero_le_one.trans hM
  let L := Real.sqrt (Fintype.card (Fin r → I))
  have hd (z : Space I) : ‖fderiv ℝ T.symm z‖ ≤ M := by
    simpa only [norm_iteratedFDeriv_one,Nat.sub_self,pow_zero,mul_one] using h 1 le_rfl hr z
  have hest := composition_point a.smooth a.inverse a.inv_smooth (a.inv_top r hr) a.half hd x
  have hy : ‖components I (invMove T) r x‖ = ‖components I (f ∘ T.symm) r x‖ := by
    rw [a.inv_eq,components_neg (a.smooth.comp a.inverse),Pi.neg_apply,norm_neg]
  rw [←hy] at hest
  have htop := (op_to_array a.smooth r (T.symm x)).trans
    (mul_le_mul_of_nonneg_left (hh r (by omega) (Nat.lt_succ_self _) _) (Real.sqrt_nonneg _))
  have herr : ‖errorArray f T.symm r x‖ ≤
      L * (Fintype.card (OrderedFinpartition r)*M^r*(V*H^(r-1))) := by
    apply array_le (by positivity)
    intro t
    exact lower hr a.smooth a.inverse hM hH hV h hh (fun i => (axes_norm t i).le) x
  unfold L at herr
  unfold reverseCost;dsimp only
  linarith only [hest,mul_le_mul_of_nonneg_left htop (pow_nonneg hm r),herr]

lemma inverse (a : SmallMap T f) (hH : 0≤H) (hV : 0≤V)
    (hh : Weight f (n+1) H V) :
    Weight (⇑T.symm) (n+1) H (reverseLimit I V n) := by
  induction n with
  | zero => intro j hj hj';omega
  | succ n ih =>
    have h := ih (fun j hj he => hh _ hj (by omega))
    intro j hj he x
    by_cases e : j<n+1
    · exact (h j hj e x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hH _))
    have hz : j=n+1 := by omega
    subst j
    by_cases h₀ : n=0
    · subst n
      rw [norm_iteratedFDeriv_one,Nat.sub_self,pow_zero,mul_one]
      exact (a.speeds x).2.trans (reverseLimit_ge _ _)
    have hm : 1 ≤ reverseLimit I V n := (by norm_num : (1:ℝ)≤2).trans (reverseLimit_ge _ _)
    rw [a.inv_top _ (by omega)]
    apply (array_to_op a.inv_smooth _ x).trans
    apply (point a (by omega : 2≤n+1) hm hH hV h hh x).trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hH _)

end HaefligerThurston.Fourier.Tower.Rescale
