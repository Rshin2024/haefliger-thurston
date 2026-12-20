import PathsBoundaryGrade

/-!
# Signed occurrences in the path complex

A price controls a single shuffle, face or action, uniformly up to
the indicated internal degree. It is independent of every matrix
row length and of the size of each level.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Wall Finsupp Refinement Refinement.Tuples Assembly.Prism

variable {I J K M A : Type} [AddCommGroup M] [Ring A] {D : DGA A} {L : Shape D}
  {E : Alphabet L K} {W : Left L M} {N R n d b : ℕ}

def Letter (E : Alphabet L K) (n : ℕ) (a : A) :=
  ∃ k, E.degree k = n ∧ E.atom k = a

structure Price (E : Alphabet L K) (W : Left L M) (N R : ℕ) where
  pos : 1 ≤ R
  mark : ℕ → M → Prop
  grade : ∀ {n z}, mark n z → z ∈ W.grade n
  unit : Letter E 0 1
  aug : ∀ k, D.e (E.atom k) = 0 ∨ D.e (E.atom k) = 1
  mul : ∀ k j, E.degree k + E.degree j ≤ N →
    Terms (Letter E (E.degree k + E.degree j)) R (E.atom k * E.atom j)
  arrow : ∀ k, E.degree k ≤ N → Terms (Letter E (E.degree k-1)) R (D.d (E.atom k))
  act : ∀ k {d z}, E.degree k + d ≤ N → mark d z →
    Terms (mark (E.degree k+d)) R (W.act (E.atom k) z)
  face : ∀ {d z}, d ≤ N → mark d z → Terms (mark (d-1)) R (W.d z)

lemma from_lists {P : List I → Prop} {Q : M → Prop} {v : Raw I} (h : ListBound P n v)
    (f : Raw I →+ M) (e : ∀ xs, P xs → Terms Q b (f (word xs))) : Terms Q (n*b) (f v) := by
  induction h with
  | empty => rw [map_zero];exact Terms.empty
  | one a => rw [one_mul];exact e _ a
  | neg _ a => rw [map_neg];exact a.neg
  | add _ _ a c => rw [map_add,add_mul];exact a.add c
  | weaker _ l a => exact a.enlarge (Nat.mul_le_mul_right _ l)

namespace Price
variable (P : Price E W N R)

def Token (P : Price E W N R) (w : Key I K → ℕ) (n : ℕ) (u : Chain I K M) : Prop :=
  ∃ p z d, P.mark d z ∧ w p + d = n ∧ single p z = u

def input (P : Price E W N R) (h : I → ℕ) (n : ℕ) (u : I →₀ M) :=
  ∃ i z d, P.mark d z ∧ h i + d = n ∧ single i z = u

lemma mark_token (w : Key I K → ℕ) (p : Key I K) {z : M} (e : P.mark d z) :
    P.Token w (w p+d) (single p z) := ⟨p,z,d,e,rfl,rfl⟩

lemma token_mem (w : Key I K → ℕ) {u : Chain I K M} (e : Terms (P.Token w n) b u) :
    u ∈ W.totalGrade w n := by
  apply e.mem
  rintro _ ⟨p,z,d,g,r,rfl⟩
  exact W.single_grade r (P.grade g)

lemma input_mem (h : I → ℕ) {u : I →₀ M} (e : Terms (P.input h n) b u) :
    u ∈ W.totalGrade h n := by
  apply e.mem
  rintro _ ⟨i,z,d,g,r,rfl⟩
  exact W.single_grade r (P.grade g)

lemma weight (p : Key I K) (e : E.wt p+d ≤ N) : E.mass p+d ≤ N := by
  rw [E.wt_mass] at e;omega

lemma mass_head (i : I) (k : K) {u : Chain I K M}
    (e : Terms (P.Token E.mass n) b u) :
    Terms (P.Token E.mass (E.degree k + n)) b (E.prepend i (E.atom k) u) := by
  apply e.change
  rintro _ ⟨p,z,d,h,r,rfl⟩
  rw [E.prepend_single]
  exact ⟨_,_,_,h,by rw [E.mass_step];omega,rfl⟩

lemma wt_head (i : I) (k : K) {u : Chain I K M}
    (e : Terms (P.Token E.wt n) b u) :
    Terms (P.Token E.wt (E.degree k + 1 + n)) b (E.prepend i (E.atom k) u) := by
  apply e.change
  rintro _ ⟨p,z,d,h,r,rfl⟩
  rw [E.prepend_single]
  exact ⟨_,_,_,h,by rw [E.wt_step];omega,rfl⟩

include P in
lemma pow_mono {n m : ℕ} (e : n ≤ m) : R^n ≤ R^m := Nat.pow_le_pow_right P.pos e

lemma gate_width (keep : I → Prop) (w : Key I K → ℕ) (i : I) {z : M}
    (e : P.mark d z) :
    Terms (P.Token w (w (i,[])+d)) 1 (gate K keep i z) := by
  classical
  unfold gate
  split
  · exact Terms.single (P.mark_token _ (i,[]) e)
  rw [AddMonoidHom.zero_apply];exact Terms.empty

lemma post_width (w : Key I K → ℕ) (p : Key I K) {z : M}
    (e : P.mark d z) (k : K) (l : E.degree k+d ≤ N) :
    Terms (P.Token w (w p+(E.degree k+d))) R (post I K (W.act (E.atom k)) (single p z)) := by
  rw [post_single]
  exact (P.act k l e).change (singleAddHom p) (fun _ h => P.mark_token _ _ h)

end Price
end HaefligerThurston.Paths
