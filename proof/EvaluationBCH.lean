import EvaluationOperator
import HopfMaps
/-!
# From an associative BCH polynomial to the reversed pullback law

The normalization used here factors one z out of a Lie monomial of
positive length. This is defined without cancellation and works also
when z is not a regular element.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Hopf IsNilpotent
attribute [local instance 100] LieRing.ofAssociativeRing

def pick {A : Type} (x y : A) (i : Bool) := if i then y else x

/-- Every associative word in x and y of length at least n is zero. -/
def Vanishes {A : Type} [Ring A] (n : ℕ) (x y : A) :=
  ∀ l : List Bool, n ≤ l.length → (l.map (pick x y)).prod = 0

/-- Ordinary algebraic BCH statement for a chosen finite list of Lie
terms. No chart, evaluation, vector field or analytic bounds occur. -/
def BCH (n : ℕ) (ts : Terms) :=
  ∀ (A : Type) [Ring A] [Algebra ℚ A], ∀ x y : A, Vanishes n x y →
    exp (law ts x y) = exp x * exp y

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℚ A]
  {C : Chart ι A} {z : A} {n : ℕ} {ts : Terms}

lemma scaled_vanishes (hz : Flat C z) (n : ℕ) (X Y : ι → A) :
    Vanishes n (scaled hz n X) (scaled hz n Y) := by
  let F := fun i => pick (scaled hz n X) (scaled hz n Y) i
  have e (l : List Bool) (f : A) : ∃ a : A,
      (l.map F).prod (proj z n f) = proj z n (z^l.length*a) := by
    induction l with
    | nil => exact ⟨f,by simp⟩
    | cons i l ih =>
      obtain ⟨a,ha⟩ := ih
      rw [List.map_cons,List.prod_cons,Module.End.mul_apply,ha,List.length_cons, pow_succ']
      cases i
      · exact ⟨act C X a,by
          change scaled hz n X _ = _
          rw [scaled_apply,act_const (hz.pow _),mul_assoc]⟩
      · exact ⟨act C Y a,by
          change scaled hz n Y _ = _
          rw [scaled_apply,act_const (hz.pow _),mul_assoc]⟩
  intro l hl
  apply LinearMap.ext;intro x
  obtain ⟨f,rfl⟩ := (divisible z n).mkQ_surjective x
  obtain ⟨a,ha⟩ := e l f
  rw [ha]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (dvd_mul_of_dvd_left (pow_dvd_pow z hl) _)

lemma scaled_bracket (hz : Flat C z) (n : ℕ) (X Y : ι → A) :
    scaled hz n (z • vfBracket C X Y) = ⁅scaled hz n X, scaled hz n Y⁆ := by
  rw [scaled,scaled,scaled,←rep_lie]
  congr 1
  funext i
  change z * (z * (act C X (Y i) - act C Y (X i))) =
    act C (z • X) (z * Y i) - act C (z • Y) (z * X i)
  rw [act_mulfield,act_mulfield,act_const hz,act_const hz]
  ring

lemma scaled_add (hz : Flat C z) (n : ℕ) (X Y : ι → A) :
    scaled hz n (X+Y) = scaled hz n X + scaled hz n Y := by
  simp only [scaled, smul_add, rep_add]

lemma scaled_rat (hz : Flat C z) (n : ℕ) (q : ℚ) (X : ι → A) :
    scaled hz n (q • X) = q • scaled hz n X := by
  rw [scaled,scaled,smul_comm z q,rep_smul]

def tree (C : Chart ι A) (z : A) (U V : ι → A) : Term → ι → A
  | .first => U
  | .second => V
  | .bracket a b => z • vfBracket C (tree C z U V a) (tree C z U V b)

def extra (C : Chart ι A) (z : A) (U V : ι → A) : Terms → ι → A
  | [] => 0
  | (c,a,b)::l => c • tree C z U V (.bracket a b) + extra C z U V l

def merge (C : Chart ι A) (z : A) (ts : Terms) (U V : ι → A) :=
  U + V + extra C z U V ts

lemma tree_rep (hz : Flat C z) (n : ℕ) (U V : ι → A) (t : Term) :
    scaled hz n (tree C z U V t) = t.eval (scaled hz n U) (scaled hz n V) := by
  induction t with
  | first | second => rfl
  | bracket a b ha hb =>
    rw [tree, scaled_bracket, ha, hb, Term.eval]

lemma merge_rep (hz : Flat C z) (n : ℕ) (U V : ι → A) (ts : Terms) :
    scaled hz n (merge C z ts U V) = law ts (scaled hz n U) (scaled hz n V) := by
  rw [merge, scaled_add, scaled_add, law]
  congr 1
  induction ts with
  | nil => rw [extra,scaled,smul_zero,rep_zero,correction]
  | cons t ts ih =>
    obtain ⟨c,a,b⟩ := t
    rw [extra,scaled_add,scaled_rat,tree_rep,Term.eval,ih,correction]

theorem reverse_bch (h : BCH n ts) (hz : Flat C z) (U V : ι → A) :
    exp (-scaled hz n V) * exp (-scaled hz n U) = exp (-scaled hz n (merge C z ts U V)) := by
  have ha : IsNilpotent (scaled hz n U) := ⟨n,scaled_nil hz n U⟩
  have hb : IsNilpotent (scaled hz n V) := ⟨n,scaled_nil hz n V⟩
  have hc : IsNilpotent (scaled hz n (merge C z ts U V)) :=
    ⟨n,scaled_nil hz n _⟩
  have e := h _ _ _ (scaled_vanishes hz n U V)
  rw [←merge_rep] at e
  apply (isUnit_exp hc).mul_left_cancel
  rw [exp_mul_exp_neg_self hc, e, mul_assoc, ←mul_assoc (exp (scaled hz n V)),
    exp_mul_exp_neg_self hb, one_mul, exp_mul_exp_neg_self ha]

theorem bch_polynomial (h : BCH n ts) (hz : Flat C z) (U V : ι → A) (f : A) :
    Cong z n (taylor C z n V (taylor C z n U f)) (taylor C z n (merge C z ts U V) f) := by
  rw [←proj_eq, ←action_taylor hz, ←action_taylor hz, ←action_taylor hz,
    ←Module.End.mul_apply, reverse_bch h]

end HaefligerThurston.Evaluation
