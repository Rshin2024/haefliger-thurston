import EvaluationAgreement
import EvaluationSubstitution
/-!
# Recovery of the input by a universal word

The motion giving the target of the first word is the negative flow
of the order-D coordinate logarithm. Its Taylor expansion is compared
at the same scale as every other letter in the word.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Hopf
variable {ι J : Type} [Fintype ι] [DecidableEq ι]

section algebra
variable {A : Type} [CommRing A] [Algebra ℚ A] {C : Chart ι A} {z : A}

lemma op_scale (hz : Flat C z) (X : ι → A) (k : ℕ) (f : A) :
    op C (z • X) k f = z^k * op C X k f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [op_succ,ih,act_mulfield,act_const (hz.pow k),op_succ,pow_succ',mul_assoc]

lemma taylor_scale (hz : Flat C z) (X : ι → A) (n : ℕ) (f : A) (t : A) :
    taylor C t n (z • X) f = taylor C (t*z) n X f := by
  unfold taylor
  apply Finset.sum_congr rfl;intro k _
  rw [op_scale hz, mul_pow];simp only [Algebra.smul_def];ring

lemma scale_exp (hz : Flat C z) (d n : ℕ) (X : ι → A) (f : A) :
    IsNilpotent.exp (-rep hz n (fun i => z^(d+1) * X i)) (proj z n f) =
    proj z n (taylor C (z^(d+1)) n X f) := by
  rw [pow_succ']
  change IsNilpotent.exp (-rep hz n ((z*z^d) • X)) _ = _
  rw [← smul_smul, ←taylor_scale (hz.pow d)]
  exact action_taylor hz n _ _

end algebra

theorem Motion.carries_power {d : ℕ} (Φ : Motion ι J (d+1)) (n : ℕ) :
    Carries n Φ.perm (operator n (fun i => time ι J ^ (d+1) * Φ.X i)) := by
  intro f
  refine ⟨Φ.pull f,fun _ _ => rfl,?_⟩
  rw [operator, scale_exp, proj_eq]
  exact (Φ.expansion n f).power.weaken (by nlinarith)

namespace Slots
variable {n N : ℕ} {s₀ s t : ℝ} {ts : Terms}
attribute [local instance] coeffRing

def oneArg (U : Vec ι J) : Args ι J 1 := fun p => U p.2

lemma gen_atOne (hs : 0 < s₀) (h : s₀ < s) (hN : 4 < N)
    (U : Vec ι J) (hu : ∀ i, U i ∈ region ι J 0) :
    gen s 2 (N+1) (oneArg U) (Input.atOne ι hs h hN) = fun i => time ι J ^ 4 * U i := by
  funext i
  change (evalP (oneArg U)).hom (packed ι 1 s 2 (N+1) (Input.atOne ι hs h hN) i) = _
  unfold Input.atOne
  rw [packed_symbol,symbol,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    RingHom.map_mul,RingHom.map_pow,evalP_X,RingHom.map_mul,evalP_cut,evalP_raw]
  exact congrArg (fun a => time ι J ^ 4 * a) ((plateau ι J hs).inner _ (hu i))

def letter (h : s ≤ 1) (N : ℕ) (U : Vec ι J) :=
  alphabet h (show 1 ≤ 2 by decide) (N+1) (oneArg (normalize 4 N U))

def pair (h : t ≤ 1) (N : ℕ) (U V : Vec ι J) :=
  alphabet h (show 1 ≤ 1 by decide) N (both (normalize 4 N U) (normalize 4 N V))

def target (E : Existence ι) (N : ℕ) (U : Vec ι J)
    (hu : ∀ i, U i ∈ region ι J 0) : Motion ι J 4 :=
  Motion.make E (by decide) (normalize 4 N U)
    (fun i => region_le zero_le_one (normalize_support 4 N hu i))

theorem recover (E : Existence ι) (hs : 0 < s₀) (h : s₀ < s) (he : s ≤ 1)
    (hN : 4 < N) (hb : BCH (N+1) ts) {u : FreeGroup (Single ι s N)}
    (hword : Exp.eval (assoc ι (a:=2) (by decide) hb) u = Input.atOne ι hs h hN)
    (U : Vec ι J) (hu : ∀ i, U i ∈ region ι J 0) :
    Agree (N+1) (actual ((letter he N U).word E u)) (points (translate 4 U)) := by
  have hw := (letter he N U).word_carries E hb (assoc ι (a:=2) (by decide) hb) u
  rw [hword] at hw
  have e : (letter he N U).gen (Input.atOne ι hs h hN) =
      (fun i => time ι J ^ 4 * (target E N U hu).X i) :=
    gen_atOne hs h hN _ (normalize_support 4 N hu)
  rw [e] at hw
  exact (hw.agree ((target E N U hu).carries_power (d:=3) _) rfl).trans
    (((target E N U hu).recovers (n:=N) U rfl).weaken (by omega))

end Slots
end HaefligerThurston.Evaluation
