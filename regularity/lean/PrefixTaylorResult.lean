import PrefixTaylorAgreement
/-!
# Uniform statements for the projected logarithm used in the manuscript

The section is defined on deck-equivariant lifts. It sends the identity
to zero and preserves all translation symmetries. Its stability at a pair
of nearby maps needs no choice of any witness.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded.Taylor
open Smooth Polynomial Finset Torus
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {g j : Torus.Field ι}
  {t H h R : ℝ}

lemma formal_zero (ι : Type) [Fintype ι] [DecidableEq ι] (n k : ℕ) :
    Evaluation.log (realChart ι) X n 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    have e : Evaluation.nonlinear (realChart ι) X n 0 i = 0 := by
      apply Finset.sum_eq_zero;intro a _
      rw [Evaluation.op_succ]
      simp [act]
    simp [Evaluation.log,ih,e]

lemma logAt_zero (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    logAt n (0:Torus.Field ι) = 0 := by
  have hc (i : ι) : component 0 i = 0 := by
    apply Subtype.ext;funext x
    exact component_apply (Regular.zero ι) i x
  have he : (fun i => C (component (0:Torus.Field ι) i)) = (0:TimeField ι) := by
    funext i;rw [hc,map_zero];rfl
  rw [logAt,he,formal_zero]
  funext a
  rw [grades]
  split
  · funext x;ext i
    change value x ((0:(Fun ι)[X]).coeff (a-1)) = 0
    rw [coeff_zero,map_zero]
  · rfl

theorem canonical_id (n : ℕ) (t : ℝ) (hH : 0 ≤ H) :
    canonical n t H (id:Torus.Field ι) = 0 := by
  have e : input n t H (id:Torus.Field ι) = 0 := by
    rw [input,sub_self,(Cube.zero ι _).fix (by unfold nominal;positivity),smul_zero]
  rw [canonical,logarithm,e,logAt_zero]
  simp only [total,Pi.zero_apply,smul_zero,Finset.sum_const_zero,encode_zero t hH]

theorem canonical_shift (n : ℕ) (ht : 0<t) (hu : t≤1) (hH : 1≤H)
    (hg : Torus.Chart g) {v : Space ι} (hv : Torus.Commutes v g) (a : ℕ) :
    Torus.Invariant v (canonical n t H g a) := by
  have hp : Phase.Periodic (Phase.standard ι) (g-id) := by
    intro w x
    rw [Pi.sub_apply,Pi.sub_apply,hg.deck w,id_eq,id_eq,add_sub_add_left_eq_sub]
  obtain ⟨C,hC⟩ := hp.bound (hg.continuous.sub continuous_id)
  let M := max (max H 2) (C/t)
  have e : Range t H H M :=
    ⟨ht,hu,hH,le_rfl,(le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _)⟩
  let p : Window ι n := ⟨t,H,H,M,e⟩
  have he : C ≤ t*p.M := by
    rw [mul_comm,←div_le_iff₀ ht]
    exact (le_max_right _ _).trans p.mR
  exact p.shift hg (fun x => (hC x).trans he) hv a

namespace Window
variable (p : Window ι n)

lemma toll_le : p.toll ≤ p.budget :=
  (le_add_of_nonneg_right p.pay_nn).trans (le_add_of_nonneg_right p.pair_nn)

lemma pay_le : p.pay ≤ p.budget :=
  (le_add_of_nonneg_left p.toll_nn).trans (le_add_of_nonneg_right p.pair_nn)

lemma pair_le : p.pair ≤ p.budget := le_add_of_nonneg_left (add_nonneg p.toll_nn p.pay_nn)

lemma gap_le : p.gap ≤ p.budget := by
  have a := p.gap_nn
  have b := p.hR
  have c := p.kL
  apply le_trans _ p.pay_le
  unfold pay
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

lemma field_le : loss ι p.L * p.gap ≤ p.budget := by
  have a := p.gap_nn
  have b := p.hR
  have c := p.kL
  apply le_trans _ p.pay_le
  unfold pay
  linarith [mul_nonneg (zero_le_one.trans c) a,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (n+2)) b]

lemma close (ht : p.t*p.toll ≤ 1) (hg : Continuous g) (hj : Continuous j)
    (hg₀ : Near (p.t*p.R) g id) (hj₀ : Near (p.t*p.R) j id)
    (he : Near (p.t^(n+2)*p.R) g j) (a : ℕ) (ha : a ∈ Ico 1 (n+2)) (i : ι) (k : ι → ℤ) :
    ‖modes (canonical n p.t p.H g a) i k - modes (canonical n p.t p.H j a) i k‖ ≤
      p.t^(n+2-a)*p.pair := by
  have e := mul_le_mul_of_nonneg_left p.mR p.range.pos.le
  have h₁ := hg₀.mono e
  have h₂ := hj₀.mono e
  exact encode_close p.range.pos (zero_le_one.trans p.hH) p.pair_nn ha
    (p.log_cube h₁).smooth.continuous (p.log_cube h₂).smooth.continuous
    (p.log_close ht hg hj h₁ h₂ he) i k

end Window

theorem uniform (ι : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    ∃ b : ℕ, ∀ t H h R, Range t H h R → t*R^b ≤ 1 →
      (∀ (g : Torus.Field ι) (J : Jet ι), Continuous g → Represents t H h R (n+2) J g →
        Represents t H (min H (((n+2:ℕ):ℝ)*h)) (R^b) (n+2) (canonical n t H g) g ∧
        Near (t^(n+2)*R^b) (logarithm n t H g) (total t (n+2) J) ∧
        Near (t^(n+2)*R^b) (total t (n+2) (canonical n t H g)) (total t (n+2) J)) ∧
      (∀ g j : Torus.Field ι, Continuous g → Continuous j →
        Near (t*R) g id → Near (t*R) j id → Near (t^(n+2)*R) g j →
        ∀ a ∈ Ico 1 (n+2), ∀ i k,
          ‖modes (canonical n t H g a) i k - modes (canonical n t H j a) i k‖ ≤ t^(n+2-a)*R^b) := by
  obtain ⟨b,hb⟩ := (budget_cost ι n).bound
  refine ⟨b,fun t H h R e ht => ?_⟩
  let p : Window ι n := ⟨t,H,h,R,e⟩
  have h₀ : p.budget ≤ R^b := hb p
  have hu : p.t*p.toll ≤ 1 :=
    (mul_le_mul_of_nonneg_left (p.toll_le.trans h₀) e.pos.le).trans ht
  refine ⟨fun g J hg hJ => ⟨enlarge e.pos.le (p.pay_le.trans h₀) (p.represents hu hg hJ),
    (p.log_error hu hg hJ).mono (mul_le_mul_of_nonneg_left (p.gap_le.trans h₀)
      (pow_nonneg e.pos.le _)),
    (p.total_error hu hg hJ).mono (mul_le_mul_of_nonneg_left (p.field_le.trans h₀)
      (pow_nonneg e.pos.le _))⟩,?_⟩
  intro g j hg hj hg₀ hj₀ he a ha i k
  exact (p.close hu hg hj hg₀ hj₀ he a ha i k).trans (mul_le_mul_of_nonneg_left
    (p.pair_le.trans h₀) (pow_nonneg e.pos.le _))

end HaefligerThurston.Prefix.Graded.Taylor
