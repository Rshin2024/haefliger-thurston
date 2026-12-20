import PathsPosColumns

/-!
# Directed occurrence estimates for bar paths

Labels may depend on both owners of each step. Vertical labels also
depend on the first owner and on the remaining total degree. We use
one provisional label class after taking an ordinary face and one
ready class after the position splitting.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Wall Refinement Refinement.Tuples
open Finsupp (single singleAddHom)
open scoped Classical

variable {I J K A M : Type} [Ring A] [AddCommGroup M] {D : DGA A} {L : Shape D}
  {E : Alphabet L K} {W : Left L M} {N F r d n b : ℕ}

def NamedLetter (E : Alphabet L K) (test : K → Prop) (d : ℕ) (a : A) :=
  ∃ k, test k ∧ E.degree k = d ∧ E.atom k = a

structure Motion (E : Alphabet L K) (I : Type) (N F : ℕ) where
  positive : 1 ≤ F
  edge : I → I → K → Prop
  ident : ∀ i, NamedLetter E (edge i i) 0 1
  aug : ∀ k, D.e (E.atom k) = 0 ∨ D.e (E.atom k) = 1
  mul : ∀ {i j h k m}, edge i j k → edge j h m → E.degree m + E.degree k ≤ N →
    Terms (NamedLetter E (edge i h) (E.degree m + E.degree k)) F (E.atom m * E.atom k)
  arrow : ∀ {i j k}, edge i j k → E.degree k ≤ N →
    Terms (NamedLetter E (edge i j) (E.degree k-1)) F (D.d (E.atom k))

structure Guide (T : Motion E I N F) (W : Left L M) where
  mark : ℕ → I → ℕ → M → Prop
  face : ℕ → I → ℕ → M → Prop
  weaken : ∀ {r i d z}, r≤N → d≤N → face r i d z → mark r i d z
  grade : ∀ {r i d z}, r≤N+1 → d≤N → mark r i d z → z ∈ W.grade d
  idle : ∀ {r i d z}, r<N → d≤N → mark (r+1) i d z → face r i d z
  down : ∀ {r i d z}, r<N → d+1≤N → mark (r+1) i (d+1) z → Terms (face r i d) F (W.d z)
  act : ∀ {r i j k d z}, r≤N → E.degree k+d≤N → T.edge i j k → mark (r+1) i d z →
    Terms (face r j (E.degree k+d)) F (W.act (E.atom k) z)
  split : ∀ {r i d}, r≤N → d≤N → Pos.Splits (face r i d) (mark r i d) F

namespace Motion
variable (T : Motion E I N F) (π : J → I)

def steps : J → List (K × J) → Prop
  | _,[] => True
  | i,(k,j)::l => T.edge (π i) (π j) k ∧ steps j l

def flies (p : Key J K) := T.steps π p.1 p.2

lemma step_iff (i : J) (k : K) (p : Key J K) :
    T.flies π (step i k p) ↔ T.edge (π i) (π p.1) k ∧ T.flies π p := by
  rw [flies,step,steps];rfl

def packet (z : M) (i : J) (w : Key J K → ℕ) (n : ℕ) (v : Chain J K M) :=
  ∃ p, p.1=i ∧ T.flies π p ∧ w p=n ∧ single p z=v

def stamp (g : I → ℕ → M → Prop) (w : Key J K → ℕ) (n : ℕ) (v : Chain J K M) :=
  ∃ p z d, T.flies π p ∧ g (π p.1) d z ∧ w p+d=n ∧ single p z=v

lemma root_packet (z : M) (i : J) (w : Key J K → ℕ) :
    T.packet π z i w (w (i,[])) (root K i z) :=
  ⟨(i,[]),rfl,trivial,rfl,rfl⟩

lemma packet_mass {k : K} {i j : J} {z : M} {u : Chain J K M}
    (e : T.edge (π i) (π j) k) (h : Terms (T.packet π z j E.mass n) b u) :
    Terms (T.packet π z i E.mass (E.degree k+n)) b (E.prepend i (E.atom k) u) := by
  apply h.change
  rintro _ ⟨p,rfl,g,d,rfl⟩
  rw [E.prepend_single]
  exact ⟨_,rfl,(T.step_iff ..).mpr ⟨e,g⟩,by rw [E.mass_step,d],rfl⟩

lemma packet_wt {k : K} {i j : J} {z : M} {u : Chain J K M}
    (e : T.edge (π i) (π j) k) (h : Terms (T.packet π z j E.wt n) b u) :
    Terms (T.packet π z i E.wt (E.degree k+1+n)) b (E.prepend i (E.atom k) u) := by
  apply h.change
  rintro _ ⟨p,rfl,g,d,rfl⟩
  rw [E.prepend_single]
  exact ⟨_,rfl,(T.step_iff ..).mpr ⟨e,g⟩,by rw [E.wt_step,d],rfl⟩

lemma stamp_of_packet {z : M} {i : J} {u : Chain J K M} {w : Key J K → ℕ}
    {g : I → ℕ → M → Prop} (e : g (π i) d z) (h : Terms (T.packet π z i w n) b u) :
    Terms (T.stamp π g w (n+d)) b u := by
  apply h.relax
  rintro _ ⟨p,rfl,l,h,rfl⟩
  exact ⟨_,_,_,l,e,by rw [h],rfl⟩

include T in
lemma power {x y : ℕ} (e : x≤y) : F^x ≤ F^y := Nat.pow_le_pow_right T.positive e

end Motion
end HaefligerThurston.Paths
