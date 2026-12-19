import PrefixTaylorClock
/-!
# The projected inverse Taylor section

First project the actual displacement onto the nominal cube. Evaluate
the inverse Taylor polynomial at this band-limited displacement. Then
encode the result once in the nominal shells. No effective radius or
allowance occurs in these three operations.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded.Taylor
open Smooth Polynomial Finset Torus
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} {g j : Torus.Field ι}

def input (n : ℕ) (t H : ℝ) (g : Torus.Field ι) :=
  t⁻¹ • select (nominal H (n+2)) (g-id)

def logarithm (n : ℕ) (t H : ℝ) (g : Torus.Field ι) :=
  total t (n+2) (logAt n (input n t H g))

def canonical (n : ℕ) (t H : ℝ) (g : Torus.Field ι) :=
  encode t H (n+2) (logarithm n t H g)

omit [DecidableEq ι] in
lemma scalar_cube {L : ℝ} {F : Torus.Field ι} (u : Cube L F) (c : ℝ) : Cube L (c • F) := by
  refine ⟨⟨(contDiff_const (c:=c)).smul u.smooth,
    fun v x => congrArg (fun y => c • y) (u.per v x)⟩,?_⟩
  intro i k hk
  rw [modes_scale,u.vanish i k hk,smul_zero]

namespace Window
variable (p : Window ι n)

def approximate (g : Torus.Field ι) := id + select p.L (g-id)

lemma input_cube (g : Torus.Field ι) : Cube p.L (input n p.t p.H g) :=
  scalar_cube (select_cube (zero_le_one.trans p.hL) _) _

lemma input_bound (h : Near (p.t*p.M) g id) (i : ι) (k : ι → ℤ) :
    ‖modes (input n p.t p.H g) i k‖ ≤ p.A := by
  rw [input,modes_scale,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr p.range.pos.le)]
  exact (mul_le_mul_of_nonneg_left (select_mon p.L h.small i k) (inv_nonneg.mpr p.range.pos.le)).trans
    ((inv_mul_cancel_left₀ p.range.pos.ne' p.M).le.trans p.awide)

lemma projected (g : Torus.Field ι) : p.approximate g = id+p.t • input n p.t p.H g := by
  rw [approximate,input,smul_inv_smul₀ p.range.pos.ne'];rfl

lemma exact_input (g : Torus.Field ι) :
    Near (p.t^(n+2)*p.A) (p.approximate g) (id+p.t • input n p.t p.H g) := by
  intro x
  rw [p.projected,sub_self,norm_zero]
  exact mul_nonneg (pow_nonneg p.range.pos.le _) (p.mpos.trans p.awide)

lemma expansion (h : Near (p.t*p.M) g id) :
    Represents p.t p.L p.L p.Q (n+2) (logAt n (input n p.t p.H g)) (p.approximate g) :=
  ((uniform_start ι n).choose_spec p.t p.L p.L p.A p.arange _ _
    (p.input_cube g) (p.input_bound h) (p.exact_input g)).1

lemma log_cube (h : Near (p.t*p.M) g id) : Cube p.D (logarithm n p.t p.H g) :=
  (p.expansion h).toEffective.cube (zero_le_one.trans p.hL)

lemma log_small (h : Near (p.t*p.M) g id) : Small (p.t*p.B) (logarithm n p.t p.H g) := by
  have e := (p.expansion h).toEffective.field p.range.pos p.range.unit p.qpos p.hL (by omega)
  exact e.mono (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left p.mpos) p.range.pos.le)

lemma approximation_error (h : Near (p.t*p.M) g id) :
    Near (p.t^(n+2)*p.Q) (p.approximate g) (omega (logarithm n p.t p.H g)) :=
  (p.expansion h).close

lemma shift (hg : Torus.Chart g) (h : Near (p.t*p.M) g id)
    {v : Space ι} (hv : Torus.Commutes v g) (a : ℕ) :
    Torus.Invariant v (canonical n p.t p.H g a) := by
  have he : Phase.Periodic (Phase.standard ι) (g-id) := by
    intro w x
    rw [Pi.sub_apply,Pi.sub_apply,hg.deck w,id_eq,id_eq,add_sub_add_left_eq_sub]
  have h₀ : Torus.Invariant v (g-id) := by
    intro x
    rw [Pi.sub_apply,Pi.sub_apply,hv,id_eq,id_eq,add_sub_add_left_eq_sub]
  have hi : Torus.Invariant v (input n p.t p.H g) :=
    fun x => congrArg (fun y : Space ι => p.t⁻¹ • y) (select_invariant p.L he h₀ x)
  have hj := ((uniform_start ι n).choose_spec p.t p.L p.L p.A p.arange _ _
    (p.input_cube g) (p.input_bound h) (p.exact_input g)).2 v hi
  apply encode_shift p.t (zero_le_one.trans p.hH) _ (p.log_cube h).toRegular _ a
  intro x
  rw [logarithm,total,Finset.sum_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [Pi.smul_apply,Pi.smul_apply,hj k x]

end Window
end HaefligerThurston.Prefix.Graded.Taylor
