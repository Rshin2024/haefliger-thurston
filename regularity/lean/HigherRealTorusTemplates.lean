import HigherRealTorusNatural

/-!
# Integral bar templates on the torus

For each dimension bound choose the exponent once. At every higher
precision the same exponent admits a family of finite signed lists.
The equalities are in the actual periodic jet groups.
-/

noncomputable section
namespace HaefligerThurston.TorusJets
open Prefix.Phase Evaluation Hopf Polynomial Precision
attribute [local instance] coeffRing

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Frame ι} {q N i : ℕ}

structure Schedule (b : Frame ι) (q : ℕ) where
  K : ℕ
  caps : ∀ j ≤ q, Cap b (Labels ι j) K
  size : q ≤ Fintype.card ι

namespace Schedule
variable (S : Schedule b q)

def d (i : ℕ) : ℕ := (S.K+1)^(q-i)
def upper (N i : ℕ) := N+S.d i-1

lemma pos (i : ℕ) : 1 ≤ S.d i := Nat.one_le_pow _ _ (by omega)

lemma down : Antitone S.d := by
  intro i j hij
  exact Nat.pow_le_pow_right (by omega : 0 < S.K+1) (Nat.sub_le_sub_left hij q)

lemma consecutive (hi : i < q) : S.d i = (S.K+1)*S.d (i+1) := by
  unfold d
  rw [show q-i = q-(i+1)+1 by omega,pow_succ']

lemma upper_mono (N : ℕ) : Antitone (S.upper N) := by
  intro i j hij
  have := S.down hij
  unfold upper;omega

lemma upper_last (N : ℕ) : S.upper N q = N := by simp [upper,d]

lemma upper_min (N i : ℕ) : N ≤ S.upper N i := by
  have := S.pos i
  unfold upper;omega

lemma loss (N : ℕ) (hi : i < q) :
    S.upper N (i+1) + S.K * S.d (i+1) ≤ S.upper N i := by
  have := S.pos (i+1)
  unfold upper
  rw [S.consecutive hi,add_mul,one_mul]
  omega

def precision (hN : S.d 0 < N) : Precision where
  d := S.d 0
  T := S.upper N 0
  positive := S.pos 0
  precision := by have := S.upper_min N 0;omega

def level (hN : S.d 0 < N) (i : ℕ) : (S.precision hN).Level where
  a := S.d i
  N := S.upper N i
  pos := S.pos i
  low := S.down (Nat.zero_le _)
  high := (S.upper_mono N (Nat.zero_le _)).trans (Nat.le_add_left _ _)

def ladder (hN : S.d 0 < N) : Ladder (S.precision hN) where
  level := S.level hN
  high i := S.upper_mono N (Nat.zero_le i)
  next _ := ⟨S.down (Nat.le_succ _),S.upper_mono N (Nat.le_succ _)⟩

abbrev tower (hN : S.d 0 < N) := (S.ladder hN).tower b

theorem kills (hN : S.d 0 < N) (hi : i < q) :
    IntegralBar.Kills ((S.tower hN).step i (i+1)) (i+1) := by
  apply ((S.ladder hN).next i).kills
  exact S.caps (i+1) hi _ _ _ _ _ (S.pos _) (S.consecutive hi).ge
    (S.loss N hi) (by omega) (hi.trans_le S.size) _ _

theorem induced_zero (hN : S.d 0 < N) (hi : i < q) :
    Hopf.induced ((S.tower hN).step i (i+1)) (i+1) = 0 :=
  IntegralBar.kills_zero _ (S.kills hN hi)

theorem templates (hN : S.d 0 < N) : Nonempty ((S.tower hN).Filled q) :=
  (S.tower hN).filled q (fun _ h => S.kills hN h)

lemma input_packed (hN : S.d 0 < N) (i j : ℕ) (k : Fin j) :
    Close X (S.upper N i)
      ((S.level hN i).packed ((S.tower hN).input i j ((S.tower hN).raw j k)))
      ((X^(S.d 0) : CoeffAt ι j) • raw ι k) := by
  intro a
  have h := (S.level hN i).input_spec ((S.precision hN).tuple b j k) a
  rw [(S.precision hN).tuple_spec] at h
  exact h

end Schedule

theorem universal_templates (b : Frame ι) (q : ℕ) (hq : q ≤ Fintype.card ι) :
    ∃ S : Schedule b q, ∀ N : ℕ, ∀ hN : S.d 0 < N, Nonempty ((S.tower hN).Filled q) := by
  obtain ⟨K,_,hK⟩ := all_used b q
  exact ⟨⟨K,hK,hq⟩,fun _ hN => Schedule.templates _ hN⟩

end HaefligerThurston.TorusJets
