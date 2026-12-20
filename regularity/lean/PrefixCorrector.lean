import PrefixCubeSymmetry
/-!
# A projected correction of the time-one equation

For a displacement chart g, let P be the sharp nominal Fourier projection.
Starting at zero, apply X ↦ P(X + E(X) − g). On the relevant ball this
map is a contraction with ratio O(t). Its Nth iterate gives a single
representative independently of any prior witness. No differentiation
of g enters the estimate.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Torus
open MeasureTheory Smooth Phase Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L t M B δ ε : ℝ}
  {F G g h : Field ι} {v : Space ι}

def residual (g F : Field ι) := (omega F-g)+F

def step (L : ℝ) (g F : Field ι) := select L (residual g F)

def solve (L : ℝ) (g : Field ι) (N : ℕ) : Field ι := (step L g)^[N] 0

omit [DecidableEq ι] in
lemma residual_cont (hf : Regular F) (hg : Chart g) : Continuous (residual g F) :=
  (hf.chart.continuous.sub hg.continuous).add hf.smooth.continuous

omit [DecidableEq ι] in
lemma residual_shift (hf : Regular F) (hg : Commutes v g) (h : Invariant v F) :
    Invariant v (residual g F) := by
  intro x
  simp only [residual,Pi.add_apply,Pi.sub_apply,omega,hf.shift v h,hg x,h x,
    add_sub_add_left_eq_sub]

omit [DecidableEq ι] in
lemma residual_per (hf : Regular F) (hg : Chart g) : Periodic (standard ι) (residual g F) :=
  fun v => residual_shift hf (hg.deck v) (hf.per v)

lemma step_cube (hl : 0 ≤ L) (g F : Field ι) : Cube L (step L g F) :=
  select_cube hl _

lemma step_shift (L : ℝ) (hf : Regular F) (hg : Chart g) (hw : Commutes v g)
    (h : Invariant v F) : Invariant v (step L g F) :=
  select_invariant L (residual_per hf hg) (residual_shift hf hw h)

lemma step_fix (hl : 0 ≤ L) (hf : Cube L F) : step L (omega F) F = F := by
  rw [step,residual,sub_self,zero_add,hf.fix hl]

lemma step_id (hl : 0 ≤ L) : step L id (0:Field ι) = 0 := by
  simpa only [omega_zero] using step_fix hl (Cube.zero ι L)

lemma solve_cube (hl : 0 ≤ L) (g : Field ι) (N : ℕ) : Cube L (solve L g N) := by
  cases N with
  | zero => exact Cube.zero ι L
  | succ n => rw [solve,Function.iterate_succ_apply'];exact step_cube hl _ _

lemma solve_shift (hl : 0 ≤ L) (hg : Chart g) (hw : Commutes v g) (N : ℕ) :
    Invariant v (solve L g N) := by
  induction N with
  | zero => exact fun _ => rfl
  | succ n ih =>
    rw [solve,Function.iterate_succ_apply']
    exact step_shift L (solve_cube hl g n).toRegular hg hw ih

lemma solve_id (hl : 0 ≤ L) (N : ℕ) : solve L id N = (0:Field ι) :=
  Function.iterate_fixed (step_id hl) N

def radius (ι : Type) [Fintype ι] (L M : ℝ) := 2 * loss ι L * M
def speed (ι : Type) [Fintype ι] (L M : ℝ) := 6 * (loss ι L)^2 * radius ι L M

structure Regime (ι : Type) [Fintype ι] (L M t : ℝ) : Prop where
  hl : 1 ≤ L
  hm : 0 ≤ M
  ht : 0 < t
  hu : t ≤ 1
  time : t * speed ι L M ≤ 1

namespace Regime
variable (u : Regime ι L M t)
include u

omit [DecidableEq ι] in
lemma loss_one : 1 ≤ loss ι L := (basic ι (zero_le_one.trans u.hl)).1

omit [DecidableEq ι] in
lemma loss_nn : 0 ≤ loss ι L := zero_le_one.trans u.loss_one

omit [DecidableEq ι] in
lemma radius_nn : 0 ≤ radius ι L M :=
  mul_nonneg (mul_nonneg (by norm_num) u.loss_nn) u.hm

omit [DecidableEq ι] in
lemma radius_le : M ≤ radius ι L M := by
  unfold radius
  exact le_mul_of_one_le_left u.hm (by linarith [u.loss_one])

omit [DecidableEq ι] in
lemma speed_nn : 0 ≤ speed ι L M :=
  mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) u.radius_nn

omit [DecidableEq ι] in
lemma half : loss ι L * (t * radius ι L M) ≤ 1/2 := by
  have e : 2*loss ι L ≤ 6*(loss ι L)^2 := by nlinarith [u.loss_one]
  have g := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e u.radius_nn) u.ht.le
  have h := u.time
  unfold speed at h
  linarith

lemma contract (hf : Cube L F) (hG : Cube L G)
    (hg : Chart g) (hh : Chart h)
    (ha : Small (t*radius ι L M) F) (hb : Small (t*radius ι L M) G)
    (hx : Near δ F G) (hy : Near ε g h) :
    Near (t * speed ι L M / 2 * δ + loss ι L * ε) (step L g F) (step L h G) := by
  have e := hf.toRegular.defect hG.toRegular hx ha ((hf.sub hG).lip u.hl hx.small)
    (mul_nonneg u.loss_nn hx.nn) (hG.lip u.hl hb) (mul_nonneg u.loss_nn hb.nn) u.half
  have h₀ : Near (loss ι L * δ * (t*radius ι L M) +
      loss ι L * (t*radius ι L M) * (2*δ) + ε) (residual g F) (residual h G) := by
    intro x
    have he : residual g F x - residual h G x =
        ((omega F-omega G)+(F-G)) x - (g x-h x) := by
      simp only [residual,Pi.add_apply,Pi.sub_apply];abel
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (e x) (hy x))
  apply (select_near u.hl (residual_cont hf.toRegular hg) (residual_cont hG.toRegular hh) h₀).mono
  exact le_of_eq (by unfold speed;ring)

lemma stable (hf : Cube L F) (hG : Cube L G)
    (hg : Chart g) (hh : Chart h)
    (ha : Small (t*radius ι L M) F) (hb : Small (t*radius ι L M) G)
    (hx : Near δ F G) (hy : Near ε g h) :
    Near (δ / 2 + loss ι L * ε) (step L g F) (step L h G) := by
  apply (u.contract hf hG hg hh ha hb hx hy).mono
  exact add_le_add_left (by nlinarith [mul_le_mul_of_nonneg_right u.time hx.nn]) _

end Regime
end HaefligerThurston.Prefix.Torus
