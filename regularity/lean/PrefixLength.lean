import EvaluationPostRows
import TameBalanced
import RowRateHeight
import RowsClock

/-!
# The seven binary calls use only bounded words in the original letters

The uniform length is four times the row length. It covers the prefix
times each successive initial part of the current commutator, including
the final prefix. No new letters from earlier rewrites are needed.
-/
noncomputable section
namespace HaefligerThurston.Prefix
open Hopf.Rewrite Summation
open scoped commutatorElement

variable {G : Type} [Group G] {A : G → Prop} {p x y : G} {n : ℕ}

lemma commutator (hx : A x) (hy : A y) : Bounded A 4 ⁅x,y⁆ := by
  rw [commutatorElement_def]
  exact (((Bounded.var hx).mul (.var hy)).mul (.inv (.var hx))).mul (.inv (.var hy))

lemma whole {w : Word G} (h : RowIn A w) : Bounded A (4*w.length) (val w) := by
  induction w with
  | nil => exact Bounded.one
  | cons a w ih =>
    have ha := h a (List.mem_cons_self ..)
    have hw := ih (fun _ hp => h _ (List.mem_cons_of_mem a hp))
    rw [val,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact (commutator ha.1 ha.2).mul hw

lemma place (hp : Bounded A n p) (hx : A x) (hy : A y) (i : Place) :
    Bounded A (n+4) (args p x y i) := by
  have a := Bounded.var hx
  have b := Bounded.var hy
  cases i with
  | unit => exact Bounded.one.mono (Nat.zero_le _)
  | x => exact a.mono (by omega)
  | y => exact b.mono (by omega)
  | ix => exact a.inv.mono (by omega)
  | iy => exact b.inv.mono (by omega)
  | start => exact hp.mono (by omega)
  | px => exact (hp.mul a).mono (by omega)
  | pxy => exact ((hp.mul a).mul b).mono (by omega)
  | pxyi => exact (((hp.mul a).mul b).mul a.inv).mono (by omega)
  | finish => exact hp.mul (commutator hx hy)

omit [Group G] in
lemma member {l : Word G} {z : G × G} (hz : z ∈ l) : 1 ≤ 4*l.length := by
  have he : l ≠ [] := List.ne_nil_of_mem hz
  have : 0 < l.length := List.length_pos_iff.mpr he
  omega

lemma follow {l : Word G} (h : RowIn A l) {P : G → Prop}
    (accept : ∀ g, Bounded A (4*l.length) g → P g) :
    RowIn P l ∧ Rows.Follows (calls (fun x y => P x ∧ P y)) 1 l := by
  constructor
  · intro z hz
    exact ⟨accept _ ((Bounded.var (h _ hz).1).mono (member hz)),
      accept _ ((Bounded.var (h _ hz).2).mono (member hz))⟩
  · intro a z b eq
    have ha := whole (w:=a) (A:=A) (fun _ hu => h _ (eq.symm ▸ List.mem_append_left _ hu))
    have hz := h z (eq.symm ▸ List.mem_append_right a (show z ∈ z::b from List.mem_cons_self))
    have len : 4*a.length+4 ≤ 4*l.length := by
      rw [eq,List.length_append,List.length_cons]
      omega
    have ea (k : Place) := accept _ ((place ha hz.1 hz.2 k).mono len)
    rw [one_mul]
    intro j
    exact ⟨ea j.slots.1,ea j.slots.2.1⟩

end HaefligerThurston.Prefix
