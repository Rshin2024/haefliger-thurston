import EvaluationPostLetters
import HopfRules
/-!
# Common smoothing of all letters and preservation of the tiny quotient tests
-/
noncomputable section
namespace HaefligerThurston.Post
open Rapid Smooth Width Evaluation Filter Hopf Summation
variable {ι X Y : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
  {G F H I : Family ι}

def Core (G : Family ι) := ∀ p, Inside (G p).val (1+p.w.val)
def Shell (G : Family ι) := ∀ p, Inside (G p).val (1+p.w.val+p.u.val)

omit [DecidableEq ι] in
lemma Shell.mul (h : Shell G) (k : Shell F) : Shell (G*F) := by
  intro p
  have e := (h p).mul (k p)
  rw [max_self] at e
  exact e

omit [DecidableEq ι] in
lemma Shell.inv (h : Shell G) : Shell G⁻¹ := fun p => (h p).inv

omit [DecidableEq ι] in
lemma Shell.word {a : X → Family ι} (h : ∀ i, Shell (a i))
    (w : FreeGroup X) : Shell (FreeGroup.lift a w) := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one];exact fun _ _ _ => rfl
  | of i => rw [FreeGroup.lift_apply_of];exact h i
  | inv_of _ k => rw [map_inv];exact k.inv
  | mul _ _ h k => rw [map_mul];exact h.mul k

structure Ordinary (G : Family ι) : Prop where
  inside : Shell G
  low : Decay 1 G
  high : Paid G

structure Raw (G : Family ι) : Prop where
  inside : Core G
  low : Decay 1 G
  high : Lost G

def Tiny (n : ℕ) (G : Family ι) := Shell G ∧ Decay n G

theorem ordinary_original (ι : Type) [Fintype ι] [DecidableEq ι] (b : Bool) :
    Ordinary (original ι b) := by
  refine ⟨fun p x hx => original_inside p b x ?_,
    (original_decay ι b).weaken (by decide),original_paid ι b⟩
  linarith [p.w.property.1,p.u.property.1]

theorem raw_letter {L : Type} [LieRing L] [LieAlgebra ℚ L]
    (A : Alphabet ι (Two ι) L s n) {ts : Terms}
    (hn : 1 ≤ n) (hb : BCH n ts) (ha : AssociativeOn ts L) (x : L) :
    Raw (Letters.raw A x) := by
  refine ⟨fun p y hy => Letters.raw_inside A x p y ?_,
    Letters.raw_decay A hn hb ha x,Letters.raw_lost A hn hb ha x⟩
  linarith [mul_le_mul_of_nonneg_right A.upper p.w.property.1.le]

lemma Same.swap (hn : 0 < n) (h : Same n G F) : Same n F G := by
  cases n with
  | zero => omega
  | succ n => exact h.symm

lemma Same.transfer (hn : 0 < n) (h : Same n G F) (k : Decay n G) : Decay n F := by
  cases n with
  | zero => omega
  | succ n =>
    unfold Same at h
    have e := k.mul h
    rwa [mul_inv_cancel_left] at e

variable [Nonempty ι] (P : Device (Space ι))

theorem Raw.post (h : Raw G) (n : ℕ) : Ordinary (smooth P n G) :=
  ⟨fun p => P.inside (h.inside p) _ _,smooth_low P n h.low,smooth_paid P n h.high⟩

theorem post_same (hn : 0 < n) (hg : Raw G) (hf : Raw F) (h : Same n G F) :
    Tiny n ((smooth P n G)⁻¹ * smooth P n F) :=
  ⟨(hg.post P n).inside.inv.mul (hf.post P n).inside,
    Same.trans hn ((smooth_same P hn hg.low).swap hn)
      (Same.trans hn h (smooth_same P hn hf.low))⟩

theorem post_word {a : X → Family ι} (hn : 0 < n)
    (h : ∀ i, Raw (a i)) (w : FreeGroup X) :
    Same n (FreeGroup.lift a w) (FreeGroup.lift (smooth P n ∘ a) w) :=
  Same.word hn (fun i => smooth_same P hn (h i).low) (fun i => (h i).low) w

theorem post_rel {a : X → Family ι} (hn : 0 < n)
    (h : ∀ i, Raw (a i)) (w : FreeGroup X) (e : Decay n (FreeGroup.lift a w)) :
    Tiny n (FreeGroup.lift (smooth P n ∘ a) w) :=
  ⟨Shell.word (fun i => ((h i).post P n).inside) w,(post_word P hn h w).transfer hn e⟩

theorem post_recover {a : X → Family ι} (hn : 0 < n)
    (h : ∀ i, Raw (a i)) (w : Word X) (g : Family ι) (hg : Shell g)
    (e : Same n (FreeGroup.lift a (freeVal w)) g) :
    Tiny n ((val (onWord (smooth P n ∘ a) w))⁻¹ * g) := by
  rw [Rewrite.eval_val]
  exact ⟨(Shell.word (fun i => ((h i).post P n).inside) _).inv.mul hg,
    Same.trans hn ((post_word P hn h (freeVal w)).swap hn) e⟩

end HaefligerThurston.Post
