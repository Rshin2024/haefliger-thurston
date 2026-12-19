import RowsReplace
import HopfBook

/-! Run the five types of local rewrites on an entire principal row.
Each pair is processed once and previously collected pairs are untouched. -/
noncomputable section
namespace HaefligerThurston.Rows
open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open scoped commutatorElement
variable {G : Type} [Group G]

structure Allowed (B : Book) (A N : G → Prop) (M : G × G → Prop)
    (active : G → G → G → Prop) (S : G → Word G) : Prop where
  steps : Run B A N M active S
  identity : A 1
  mixed : ∀ e, M e → A e.1 ∧ A e.2
  final : ∀ x, N x → A x
  start : RowIn A (S 1)
  next : ∀ p x y, active p x y → RowIn A (S (p * ⁅x,y⁆))

def Follows (active : G → G → G → Prop) (p : G) (u : Word G) :=
  ∀ (a : Word G) (e : G × G) (b : Word G), u = a ++ e :: b → active (p * val a) e.1 e.2

variable {A N : G → Prop} {M : G × G → Prop} {active : G → G → G → Prop}
  {S : G → Word G} {B : Book} {p : G} {e : G × G} {u : Word G} {W : ℕ}

lemma Follows.head (h : Follows active p (e::u)) : active p e.1 e.2 := by
  simpa [val] using h [] e u rfl

lemma Follows.tail (h : Follows active p (e::u)) :
    Follows active (p * ⁅e.1,e.2⁆) u := by
  intro a x b eq
  rw [mul_assoc]
  exact h (e::a) x b (by simp [eq])

lemma block_ge (B : Book) : 1 ≤ B.block := by unfold Book.block;omega

namespace Allowed
variable (d : Allowed B A N M active S)
include d

lemma safe_mixed {l : Word G} (hm : ∀ z ∈ l, M z) : RowIn A l := fun _ h => d.mixed _ (hm _ h)

lemma carry_safe (p : G) {l u : Word G} (hm : ∀ z ∈ l, M z) (hs : RowIn A (S p))
    (hu : RowIn A u) (hw : l.length + B.block*u.length + B.w ≤ W) :
    Safe A W (l++S p++u) := by
  refine ⟨?_,?_⟩
  · rw [List.length_append,List.length_append,d.steps.width]
    have he : u.length ≤ B.block*u.length := Nat.le_mul_of_pos_left _ (block_ge B)
    omega
  · exact (clean_cat ..).mpr ⟨(clean_cat ..).mpr ⟨d.safe_mixed hm,hs⟩,hu⟩

theorem carry (l u : Word G) (p : G) (hm : ∀ z ∈ l, M z) (hs : RowIn A (S p))
    (hu : RowIn A u) (f : Follows active p u)
    (hw : l.length + B.block*u.length + B.w ≤ W) :
    ∃ v : Word G, v.length = l.length + B.block*u.length ∧ (∀ z ∈ v, M z) ∧
      Route B.rules A W (u.length * budget B.rules W) (l ++ S p ++ u) (v ++ S (p*val u)) := by
  induction u generalizing l p with
  | nil =>
    refine ⟨l,by simp,hm,?_⟩
    rw [val,mul_one,List.append_nil]
    have h := d.carry_safe p hm hs hu hw
    rw [List.append_nil] at h
    exact Route.idle d.identity h
  | cons e u ih =>
    obtain ⟨m,hm₀,hM,r⟩ := d.steps.carry p e.1 e.2 f.head
    have ht : ∀ z ∈ l++m, M z := fun z h => (List.mem_append.mp h).elim (hm z) (hM z)
    have hn := d.next _ _ _ f.head
    have hc := (clean_cons ..).mp hu
    have pre := d.carry_safe p hm hs hu hw
    rw [List.length_cons,Nat.mul_succ] at hw
    have hc' : (l++m).length + B.block*u.length+B.w ≤ W := by
      rw [List.length_append,hm₀];omega
    have post := d.carry_safe _ ht hn hc.2 hc'
    have a : Safe A W (l ++ (S p ++ [e]) ++ u) := by simpa [List.append_assoc] using pre
    have b : Safe A W (l ++ (m ++ S (p*⁅e.1,e.2⁆)) ++ u) := by
      simpa [List.append_assoc] using post
    have localMove := replacement (R:=B.rules) d.identity (by simp [Book.rules]) r a b
    have first : Route B.rules A W (budget B.rules W)
        (l++S p++e::u) ((l++m)++S (p*⁅e.1,e.2⁆)++u) := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using localMove
    obtain ⟨v,hv,hz,t⟩ := ih _ _ ht hn hc.2 f.tail hc'
    refine ⟨v,?_,hz,?_⟩
    · rw [hv,List.length_append,hm₀,List.length_cons,Nat.mul_succ];omega
    · rw [val,←mul_assoc,List.length_cons,Nat.succ_mul, Nat.add_comm]
      exact first.append t

end Allowed
end HaefligerThurston.Rows
