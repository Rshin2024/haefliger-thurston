import PrefixTaylorSection
/-!
# The projected inverse Taylor polynomial recovers any previous witness

The inverse comparison uses the larger cube bounding the fixed
differential polynomial, independently of the actual displacement error.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded.Taylor.Window
open Smooth Polynomial Finset Torus
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {g j : Torus.Field ι}
    {J : Jet ι} (p : Window ι n)

lemma old_small (w : Effective p.t p.H p.h p.R (n+2) J) :
    Small (p.t*p.M) (total p.t (n+2) J) :=
  (w.field p.range.pos p.range.unit p.hR p.hH (by omega)).mono
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right p.hR) p.range.pos.le)

lemma near_id (w : Represents p.t p.H p.h p.R (n+2) J g) : Near (p.t*p.M) g id := by
  have e := (total_regular p.t w.regular).moves
    (w.toEffective.field p.range.pos p.range.unit p.hR p.hH (by omega))
  have a := p.range.pos
  have b := p.range.unit
  have h : p.t^(n+2)*p.R ≤ p.t*p.R :=
    mul_le_mul_of_nonneg_right (pow_le_of_le_one a.le b (by omega)) p.hR
  apply (w.close.trans e).mono
  unfold M work;linarith

lemma truncate_error (hg : Continuous g) (w : Represents p.t p.H p.h p.R (n+2) J g) :
    Near (p.t^(n+2)*p.tail) g (p.approximate g) := by
  obtain ⟨F,hF,he⟩ := (uniform_tail ι n).choose_spec _ _ _ _ p.range J g w
  have h := select_residual p.hL (hg.sub continuous_id) hF he
  intro x
  rw [approximate,Pi.add_apply,←sub_sub]
  apply (h x).trans
  unfold tail r
  exact le_of_eq (by ring)

lemma shift_difference (hg : Continuous g) (hj : Continuous j)
    (h : Near (p.t^(n+2)*p.R) g j) :
    Near (p.t^(n+2)*(loss ι p.L*p.R)) (p.approximate g) (p.approximate j) := by
  have he : Near (p.t^(n+2)*p.R) (g-id) (j-id) := by
    intro x;rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_cancel_right];exact h x
  have e := select_near p.hL (hg.sub continuous_id) (hj.sub continuous_id) he
  intro x
  rw [approximate,approximate,Pi.add_apply,Pi.add_apply,add_sub_add_left_eq_sub]
  exact (e x).trans_eq (by ring)

lemma inverse_allowance (ht : p.t*p.toll ≤ 1) :
    6*loss ι p.D*(p.t*p.B) ≤ 1 := by
  unfold toll at ht;linarith

lemma log_close (ht : p.t*p.toll ≤ 1) (hg : Continuous g) (hj : Continuous j)
    (hg₀ : Near (p.t*p.M) g id) (hj₀ : Near (p.t*p.M) j id)
    (h : Near (p.t^(n+2)*p.R) g j) :
    Near (p.t^(n+2)*p.pair) (logarithm n p.t p.H g) (logarithm n p.t p.H j) := by
  have he := ((p.approximation_error hg₀).symm.trans
    (p.shift_difference hg hj h)).trans (p.approximation_error hj₀)
  exact (Cube.close_of_omega p.hD (p.log_cube hg₀) (p.log_cube hj₀) (p.log_small hg₀)
    (p.log_small hj₀) (p.inverse_allowance ht) he).mono (le_of_eq (by unfold pair;ring))

lemma log_error (ht : p.t*p.toll ≤ 1) (hg : Continuous g)
    (w : Represents p.t p.H p.h p.R (n+2) J g) :
    Near (p.t^(n+2)*p.gap) (logarithm n p.t p.H g) (total p.t (n+2) J) := by
  have h₀ := p.near_id w
  have he := ((p.approximation_error h₀).symm.trans
    (p.truncate_error hg w).symm).trans w.close
  have ha := (w.toEffective.cube (zero_le_one.trans p.hH)).mono p.wider
  have hb := (p.old_small w.toEffective).mono (mul_le_mul_of_nonneg_left p.bwide p.range.pos.le)
  exact (Cube.close_of_omega p.hD (p.log_cube h₀) ha (p.log_small h₀) hb
    (p.inverse_allowance ht) he).mono (le_of_eq (by unfold gap;ring))

lemma total_error (ht : p.t*p.toll ≤ 1) (hg : Continuous g)
    (w : Represents p.t p.H p.h p.R (n+2) J g) :
    Near (p.t^(n+2)*(loss ι p.L*p.gap))
      (total p.t (n+2) (canonical n p.t p.H g)) (total p.t (n+2) J) := by
  have hc := (p.log_cube (p.near_id w)).smooth.continuous
  rw [canonical,recover_projection p.range.pos (zero_le_one.trans p.hH) (by omega)]
  exact (select_close p.hL hc (w.toEffective.cube (zero_le_one.trans p.hH))
    (p.log_error ht hg w)).mono (le_of_eq (by ring))

lemma canonical_effective (ht : p.t*p.toll ≤ 1) (hg : Continuous g)
    (w : Represents p.t p.H p.h p.R (n+2) J g) :
    Effective p.t p.H (min p.H (((n+2:ℕ):ℝ)*p.h)) p.pay (n+2) (canonical n p.t p.H g) := by
  have e := encode_effective p.range.pos p.range.unit (zero_le_one.trans p.hH)
    (zero_le_one.trans p.range.inner) p.hR p.gap_nn (p.log_cube (p.near_id w)).smooth.continuous
    w.toEffective (p.log_error ht hg w)
  have hr := p.hR
  have hk := p.kL
  have hh := p.gap_nn
  exact e.enlarge p.range.pos.le (le_add_of_nonneg_right (by positivity))

lemma old_lip (ht : p.t*p.toll ≤ 1) (w : Effective p.t p.H p.h p.R (n+2) J) :
    Lip (1/2) (total p.t (n+2) J) := by
  have h := ((w.cube (zero_le_one.trans p.hH)).mono p.wider).lip p.hD
    ((p.old_small w).mono (mul_le_mul_of_nonneg_left p.bwide p.range.pos.le))
  exact h.mono (by linarith [p.inverse_allowance ht])

theorem represents (ht : p.t*p.toll ≤ 1) (hg : Continuous g)
    (w : Represents p.t p.H p.h p.R (n+2) J g) :
    Represents p.t p.H (min p.H (((n+2:ℕ):ℝ)*p.h)) p.pay (n+2) (canonical n p.t p.H g) g := by
  have h := p.canonical_effective ht hg w
  have e := ((total_regular _ h.regular).stable_one (total_regular _ w.regular)
    (p.old_lip ht w.toEffective) (p.total_error ht hg w)).symm
  refine ⟨h,(w.close.trans e).mono ?_⟩
  have h₀ : 0 ≤ p.gap + ((n+2:ℕ):ℝ)*p.R :=
    add_nonneg p.gap_nn (mul_nonneg (Nat.cast_nonneg _) p.hR)
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h₀)
    (pow_nonneg p.range.pos.le _))
  exact le_of_eq (by ring)

end HaefligerThurston.Prefix.Graded.Taylor.Window
