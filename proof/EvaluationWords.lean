import EvaluationExistence

/-!
# Actual maps for all free words

A pullback on the uniform ring modulo timeⁿ is the nilpotent exponential
of the negative represented generator. Composition reverses operators.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth Hopf
variable {ι J : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

def Carries (n : ℕ) (G : Transform ι J) (Z : End (time ι J) n) :=
  ∀ f : R ι J, ∃ g : R ι J,
    (∀ p x, value x (g.val p) = value (G p x) (f.val p)) ∧
    proj (time ι J) n g = Z (proj (time ι J) n f)

def operator (n : ℕ) (U : Vec ι J) := IsNilpotent.exp (-rep (time_flat ι J) n U)

lemma Carries.one (ι J : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    Carries n (1 : Transform ι J) 1 := fun f => ⟨f,fun _ _ => rfl,rfl⟩

lemma Carries.mul {G F : Transform ι J} {X Y : End (time ι J) n}
    (h : Carries n G X) (k : Carries n F Y) : Carries n (G*F) (Y*X) := by
  intro f
  obtain ⟨g,hg,hg'⟩ := h f
  obtain ⟨v,hv,hv'⟩ := k g
  exact ⟨v,fun p x => (hv p x).trans (hg p (F p x)),hv'.trans (congrArg Y hg')⟩

lemma operator_zero (ι J : Type) [Fintype ι] [DecidableEq ι] (n : ℕ) :
    operator n (0 : Vec ι J) = 1 := by
  rw [operator,rep_zero,neg_zero,IsNilpotent.exp_zero]

lemma operator_close {U V : Vec ι J} (h : Close (time ι J) n U V) :
    operator n U = operator n V := by
  rw [operator,operator,rep_close (time_flat ι J) h]

lemma Motion.carries (Φ : Motion ι J 1) (n : ℕ) :
    Carries n Φ.perm (operator n (fun i => time ι J * Φ.X i)) := by
  intro f
  refine ⟨Φ.pull f, fun _ _ => rfl, ?_⟩
  have e := Φ.expansion n f
  rw [pow_one] at e
  change _ = IsNilpotent.exp (-scaled (time_flat ι J) n Φ.X) _
  rw [action_taylor, proj_eq]
  exact e

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {ts : Terms}

structure Alphabet (ι J L : Type) [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℚ L]
    (s : ℝ) (n : ℕ) where
  gen : L →ₗ[ℚ] (ι → R ι J)
  bracket : ∀ x y, Close (time ι J) n (gen ⁅x,y⁆) (vfBracket (chart ι J) (gen x) (gen y))
  supported : ∀ x i, gen x i ∈ region ι J s
  positive : ∀ x i, time ι J ∣ gen x i
  upper : s ≤ 1

namespace Alphabet
variable {s : ℝ} (P : Alphabet ι J L s n) (E : Existence ι)

def divided (x : L) (i : ι) := (P.positive x i).choose

lemma restore (x : L) : P.gen x = (fun i => time ι J * P.divided x i) :=
  funext fun i => (P.positive x i).choose_spec

lemma divide_support (x : L) : ∀ i, P.divided x i ∈ region ι J s := by
  apply cancel_region
  intro i
  exact Eq.mp (congrArg (fun u => u ∈ region ι J s) (congrFun (P.restore x) i)) (P.supported x i)

def motion (x : L) : Motion ι J 1 := Motion.make E (by decide) (P.divided x)
  (fun i => region_le P.upper (P.divide_support x i))

def render (x : L) := (P.motion E x).perm

def word := FreeGroup.lift (P.render E)

lemma regular (x : L) : Regular s (P.render E x) :=
  (P.motion E x).regular (P.divide_support x)

lemma carries (x : L) : Carries n (P.render E x) (operator n (P.gen x)) := by
  rw [P.restore]
  exact (P.motion E x).carries _

lemma inv_carries (x : L) :
    Carries n (P.render E x)⁻¹ (operator n (P.gen (-x))) := by
  rw [map_neg,P.restore,render,←Motion.neg_perm]
  have he : -(fun i => time ι J * P.divided x i) = (fun i => time ι J * -P.divided x i) := by
    funext i; apply Subtype.ext; funext p; apply Subtype.ext; funext y
    exact (mul_neg p.t.val (value y ((P.divided x i).val p))).symm
  rw [he]
  exact (P.motion E x).negative.carries _

theorem word_regular (u : FreeGroup L) : Regular s (P.word E u) := by
  unfold word
  induction u using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact Regular.one _ _ _
  | of x => rw [FreeGroup.lift_apply_of]; exact P.regular E x
  | inv_of x h => rw [map_inv];exact h.inv
  | mul u v hu hv => rw [map_mul];exact hu.mul hv

theorem word_carries (hb : BCH n ts) (ha : AssociativeOn ts L) (u : FreeGroup L) :
    Carries n (P.word E u) (operator n (P.gen (Exp.eval ha u))) := by
  unfold word
  induction u using FreeGroup.induction_on with
  | C1 => rw [map_one, Exp.eval_one, map_zero, operator_zero]; exact Carries.one _ _ _
  | of x => rw [FreeGroup.lift_apply_of,Exp.eval_of]; exact P.carries E x
  | inv_of x _ =>
    rw [map_inv,FreeGroup.lift_apply_of,Exp.eval_inv,Exp.eval_of]
    exact P.inv_carries E x
  | mul u v hu hv =>
    rw [map_mul,Exp.eval_mul,operator,represented_law P.gen (time_flat ι J) P.bracket P.positive hb]
    exact hu.mul hv

end Alphabet

namespace Slots
variable {s : ℝ} {a j : ℕ}
def alphabet (hs : s ≤ 1) (ha : 1 ≤ a) (n : ℕ) (v : Args ι J j) :
    Alphabet ι J (Jet ι j s a n) s n where
  gen := gen s a n v
  bracket := gen_lie v
  supported := gen_support v
  positive := gen_positive v ha
  upper := hs
end Slots
end HaefligerThurston.Evaluation
