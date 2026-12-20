import TransportCore.PathsPosCodec
import TransportCore.PathsSupport

/-! Signed row costs and the finite set on which a splitting is used. -/

noncomputable section
namespace FiniteOrderTools.Paths.Pos
open Refinement Refinement.Tuples
open Finsupp (single singleAddHom liftAddHom liftAddHom_apply_single)
open scoped Classical

variable {X Y A B : Type} [AddCommGroup A] [AddCommGroup B]
  {P : List X → Prop} {Q : List Y → Prop} {T : A → Prop} {U : B → Prop}
  {m w D F : ℕ} {r : Budget X} {u : Row X A}

def gen (q : List X × A) : Row X A := single q.1 q.2

abbrev Cost (P : List X → Prop) (T : A → Prop) :=
  Paid (@gen X A _) (fun q => P q.1 ∧ T q.2) (fun q => charge q.1)

def factor (X : Type) (m : ℕ) : Budget X →+ Budget X where
  toFun r := m • r
  map_zero' := smul_zero _
  map_add' _ _ := smul_add _ _ _

lemma factor_allot (X : Type) (m w D : ℕ) :
    factor X m (allot w D) = allot (m*w) (m*D) := by
  funext y
  change (m • (allot w D : Budget X)) y = _
  rw [Pi.smul_apply,smul_eq_mul];cases y <;> rfl

lemma priced_terms {T : A → Prop} {v : A} (e : Terms T m v)
    (g : A →+ B) {S : Type} {gen : S → B} {ok : S → Prop} {charge : S → Budget X}
    (h : ∀ a, T a → Paid gen ok charge r (g a)) :
    Paid gen ok charge (m • r) (g v) := by
  induction e with
  | zero => rw [map_zero];exact Paid.empty
  | single t => rw [one_smul];exact h _ t
  | neg _ ih => rw [map_neg];exact ih.neg
  | add _ _ ih ik => rw [add_smul,map_add];exact ih.add ik
  | enlarge _ l ih =>
    apply ih.raise
    intro i;rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    exact Nat.mul_le_mul_right _ l

namespace Cost

lemma finite (e : Cost P T r u) :
    ∃ S : Finset A, (∀ a ∈ S, T a) ∧ Cost P (· ∈ S) r u := by
  induction e with
  | zero => exact ⟨∅,by simp,Paid.zero⟩
  | @one q h =>
    exact ⟨{q.2},fun a e => (Finset.mem_singleton.mp e).symm ▸ h.2,
      Paid.one ⟨h.1,Finset.mem_singleton_self _⟩⟩
  | neg _ ih =>
    obtain ⟨S,a,t⟩ := ih
    exact ⟨S,a,t.neg⟩
  | add _ _ ih ik =>
    obtain ⟨S,a,t⟩ := ih
    obtain ⟨R,b,l⟩ := ik
    refine ⟨S∪R,fun v h => (Finset.mem_union.mp h).elim (a v) (b v),?_⟩
    exact (t.relax fun _ h => ⟨h.1,Finset.mem_union_left _ h.2⟩).add
      (l.relax fun _ h => ⟨h.1,Finset.mem_union_right _ h.2⟩)
  | raise _ le ih =>
    obtain ⟨S,a,t⟩ := ih
    exact ⟨S,a,t.raise le⟩

lemma vertical (e : Cost P T (allot w D) u) (f : A →+ B)
    (l : ∀ a, T a → Terms U F (f a)) :
    Cost P U (allot (F*w) (F*D)) (Pos.vertical X f u) := by
  rw [← factor_allot]
  apply e.map
  rintro ⟨xs,a⟩ ⟨h,k⟩
  rw [gen,vertical_single]
  exact priced_terms (l a k) (singleAddHom xs)
    (fun y v => Paid.one (t:=(xs,y)) ⟨h,v⟩)

lemma move (e : Cost P T (allot w D) u) (f : X → Y) (g : Y → X)
    (h : ∀ l, P l → ∀ x ∈ l, g (f x) = x) (a : ∀ l, P l → Q (l.map f)) :
    Cost Q T (allot w D) (Pos.move f u) := by
  have b : Cost Q T (allot (1*w) (1*D)) (Pos.move f u) := by
    apply e.shift _ 1 1 g
    rintro ⟨xs,y⟩ ⟨b,t⟩
    rw [gen,move_single]
    refine Paid.single (t:=(xs.map f,y)) ⟨a _ b,t⟩ ?_
    apply rate_test
    · exact le_rfl
    · exact fun x => ticket_bounded _ (some x)
    intro x hx
    have m : x ∈ xs.map f := by
      by_contra hn
      exact hx (by change charge (xs.map f) (some x) = 0;rw [charge,ticket_fee,ite_eq_right hn])
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
    exact ⟨v,Finset.mem_singleton.mpr (h xs b v hv).symm,hv⟩
  rwa [one_mul,one_mul] at b

lemma move_back (e : Cost P T r u) (f : X → Y) (g : Y → X)
    (h : ∀ l, P l → ∀ x ∈ l, g (f x) = x) :
    Pos.move g (Pos.move f u) = u := by
  induction e with
  | zero => simp
  | @one t ht =>
    rw [gen,move_single,move_single,List.map_map]
    have a : t.1.map (g ∘ f) = t.1 := by
      conv_rhs => rw [← List.map_id t.1]
      exact List.map_congr_left (h _ ht.1)
    rw [a]
  | neg _ ih => rw [map_neg,map_neg,ih]
  | add _ _ ih ik => rw [map_add,map_add,ih,ik]
  | raise _ _ ih => exact ih

end Cost
end FiniteOrderTools.Paths.Pos
