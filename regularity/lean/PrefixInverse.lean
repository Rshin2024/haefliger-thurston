import PrefixDisplacement
/-!
# Actual inversion and replacement on the right in a product

The true maps can be merely continuous for these estimates. The small
Lipschitz constant is needed on the generator of the approximating map.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Torus
open MeasureTheory Smooth Phase Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {t H h R B : ℝ}
  {X : Jet ι} {N : ℕ} {F G g j : Field ι}

omit [DecidableEq ι] in
lemma Regular.omega_lip (h : Regular F) (hl : Lip (1/2) F) : Lip 2 (omega F) := by
  intro x y
  let u := fun t => wind F t x - wind F t y
  have hd (t) : HasDerivAt u (-F (wind F t x) - -F (wind F t y)) t :=
    (h.velocity t x).sub (h.velocity t y)
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) hc.norm.continuousOn
  have hb (a : ℝ) (ha : a ∈ Set.Icc (0:ℝ) 1) :
      ‖-F (wind F a x) - -F (wind F a y)‖ ≤ (1/2)*‖u t‖ := by
    rw [neg_sub_neg,norm_sub_rev]
    exact (hl _ _).trans (mul_le_mul_of_nonneg_left (hm ha) (by norm_num))
  have hw := span_bound hd hb ht
  have he := norm_le_norm_sub_add (u t) (u 0)
  rw [show u 0 = x-y by simp [u,h.initial]] at he hw
  exact (hm (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)).trans
    (by change ‖u t‖ ≤ _;linarith)

omit [DecidableEq ι] in
lemma Regular.omega_negative (h : Regular F) : omega (-F) = wind F (-1) := by
  obtain ⟨K,hK⟩ := h.lip
  funext x
  have hd (t : ℝ) : HasDerivAt (fun s => wind F (-s) x) (F (wind F (-t) x)) t := by
    have e := (h.velocity (-t) x).scomp (h:=fun s => -s) t (hasDerivAt_id' t).neg
    rwa [neg_smul,one_smul,neg_neg] at e
  have e := ODE_solution_unique_univ (v:=fun _ => F) (s:=fun _ => Set.univ)
    (t₀:=0) (f:=fun t => wind (-F) t x) (g:=fun t => wind F (-t) x)
    (fun _ => hK.lipschitzOnWith)
    (fun t => ⟨by simpa only [Pi.neg_apply,neg_neg] using h.negative.velocity t x,trivial⟩)
    (fun t => ⟨hd t,trivial⟩) (by rw [neg_zero,h.negative.initial,h.initial])
  exact congrFun e 1

omit [DecidableEq ι] in
lemma Regular.inverse (h : Regular F) (x : Space ι) : omega (-F) (omega F x) = x := by
  rw [h.omega_negative,omega,h.law,neg_add_cancel,h.initial]

omit [DecidableEq ι] in
lemma Lip.negative {A : ℝ} (h : Lip A F) : Lip A (-F) := by
  intro x y
  rw [Pi.neg_apply,Pi.neg_apply,neg_sub_neg,norm_sub_rev];exact h x y

omit [DecidableEq ι] in
lemma Effective.negative (u : Effective t H h R N X) : Effective t H h R N (-X) := by
  refine ⟨fun a ha => (u.regular a ha).negative,fun i a ha => ?_⟩
  have e (k : ι → ℤ) : table (-X) i a k = -table X i a k := by
    rw [table,table,Pi.neg_apply,←zero_sub (X a),modes_sub (F:=(0:Field ι)) continuous_const
      (u.regular a ha).smooth.continuous,modes_zero,zero_sub]
  have v := u.fits i a ha
  refine ⟨fun k => ?_,fun k hk => ?_,fun k hk => ?_⟩
  · rw [e,norm_neg];exact v.1 k
  · rw [e,norm_neg];exact v.2.1 k hk
  · rw [e,v.2.2 k hk,neg_zero]

omit [DecidableEq ι] in
lemma total_neg (t : ℝ) (N : ℕ) (X : Jet ι) : total t N (-X) = -total t N X := by
  simp only [total,Pi.neg_apply,smul_neg,Finset.sum_neg_distrib]

def gentle (ι : Type) [Fintype ι] (N : ℕ) (H t R : ℝ) :=
  loss ι (nominal H N)*(t*(loss ι (nominal H N)*N*R)) ≤ 1/2

lemma Effective.gentle_lip (u : Effective t H h R N X) (ht : 0<t) (hu : t≤1)
    (hr : 0≤R) (hH : 1≤H) (hN : 2≤N) (e : gentle ι N H t R) :
    Lip (1/2) (total t N X) :=
  ((u.cube (zero_le_one.trans hH)).lip (nom_one hH hN) (u.field ht hu hr hH hN)).mono e

theorem Represents.invert (u : Represents t H h R N X g) (ht : 0<t) (hu : t≤1)
    (hr : 0≤R) (hH : 1≤H) (hN : 2≤N) (e : gentle ι N H t R) (hj : ∀ x, g (j x) = x) :
    Represents t H h (2*R) N (-X) j := by
  refine ⟨u.toEffective.negative.enlarge ht.le (by linarith),?_⟩
  have a := total_regular t u.regular
  have l := a.negative.omega_lip (u.toEffective.gentle_lip ht hu hr hH hN e).negative
  intro x
  rw [total_neg,←a.inverse (j x)]
  apply (l _ _).trans
  have d := u.close (j x)
  rw [hj,norm_sub_rev] at d
  apply (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 2)).trans
  exact le_of_eq (by ring)

omit [DecidableEq ι] in
lemma product_near (h : Regular F) (hl : Lip (1/2) F)
    (hg : Near B g (omega F)) (hj : Near B j (omega G)) :
    Near (3*B) (g ∘ j) (omega F ∘ omega G) := by
  intro x
  apply (norm_sub_le_norm_sub_add_norm_sub _ (omega F (j x)) _).trans
  apply (add_le_add (hg _) ((h.omega_lip hl _ _).trans
    (mul_le_mul_of_nonneg_left (hj x) (by norm_num)))).trans
  linarith

end HaefligerThurston.Prefix.Torus
