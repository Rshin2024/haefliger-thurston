import TransportCore.WallLevel

/-! Shuffle multiplication along a function of two variables. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


def mix (f : X → Y → Z) (a : Normal X) (b : Normal Y) :=
  induced (Function.uncurry f) (pair a b)

variable (f : X → Y → Z) (a a' : Normal X) (b b' : Normal Y)

@[simp] lemma mix_left_zero : mix f 0 b = 0 := by simp [mix]
@[simp] lemma mix_right_zero : mix f a 0 = 0 := by simp [mix]
@[simp] lemma mix_left_neg : mix f (-a) b = -mix f a b := by simp [mix]
@[simp] lemma mix_right_neg : mix f a (-b) = -mix f a b := by simp [mix]
lemma mix_left_add : mix f (a+a') b = mix f a b + mix f a' b := by simp [mix]
lemma mix_right_add : mix f a (b+b') = mix f a b + mix f a b' := by simp [mix]

lemma mix_left_sign (n : ℕ) : mix f (sign _ n a) b = sign _ n (mix f a b) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sign_succ,mix_left_neg,ih]
lemma mix_right_sign (n : ℕ) : mix f a (sign _ n b) = sign _ n (mix f a b) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sign_succ,mix_right_neg,ih]

lemma sign_add (a : Normal X) (i j : ℕ) :
    sign _ (i+j) a = sign _ i (sign _ j a) := by
  induction i with
  | zero => simp
  | succ n ih => rw [Nat.succ_add,sign_succ,ih,sign_succ]

lemma sign_swap (a : Normal X) (i j : ℕ) :
    sign _ i (sign _ j a) = sign _ j (sign _ i a) := by
  rw [←sign_add,Nat.add_comm,sign_add]

lemma mix_vertex (x : X) (y : Y) :
    mix f (simplex [x]) (simplex [y]) = simplex [f x y] := by
  rw [mix,pair_point,induced_simplex,induced_simplex];rfl

set_option maxHeartbeats 800000 in
lemma mix_based {x : X} {y : Y} {a : Normal X} {b : Normal Y}
    (ha : a ∈ based x) (hb : b ∈ based y) : mix f a b ∈ based (f x y) :=
  by
    have h := induced_based (Function.uncurry f) (pair_based ha hb)
    simp only [Function.uncurry_apply_pair] at h
    exact h

lemma mix_grade {a : Normal X} {b : Normal Y} (ha : a ∈ level X n) (hb : b ∈ level Y m) :
    mix f a b ∈ level Z (n+m) :=
  induced_level (Function.uncurry f) (pair_level ha hb)

lemma mix_boundary {a : Normal X} (ha : a ∈ level X n) (b : Normal Y) :
    d Z (mix f a b) = mix f (d X a) b + sign _ n (mix f a (d Y b)) := by
  unfold mix
  rw [induced_chain,pair_leibniz ha,map_add,sign_natural]

theorem grade_induction {P : Normal X → Prop}
    (init : ∀ (x : X) (xs : List X), xs.length = n → P (simplex (x::xs)))
    (zero : P 0) (neg : ∀ a, P a → P (-a))
    (add : ∀ a b, P a → P b → P (a+b)) {a : Normal X} (h : a ∈ level X n) : P a := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨l,e,_,rfl⟩ := h
    cases l with
    | nil => simp at e
    | cons x l => exact init x l (Nat.succ.inj e)
  | zero => exact zero
  | neg a _ ih => exact neg a ih
  | add a b _ _ ih ik => exact add a b ih ik

end FiniteOrderTools.Refinement.Tuples
