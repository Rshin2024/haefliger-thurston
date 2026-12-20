import TransportCore.PathsCubeFamily

/-!
# Polynomial bounds independent of the number of cycles

For each degree and incoming incidence, one exponent controls both
the total output width and the largest output serial number.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Cube
open Refinement Refinement.Tuples
open scoped Classical

def Poly (f : ℕ → ℕ → ℕ) : Prop := ∃ e : ℕ, ∀ M w, f M w ≤ (M+w+2)^e

namespace Poly

variable {f g : ℕ → ℕ → ℕ}

lemma left : Poly (fun M _ => M) := ⟨1,fun M w => by simp only [pow_one];omega⟩
lemma right : Poly (fun _ w => w) := ⟨1,fun M w => by simp only [pow_one];omega⟩
lemma const (x : ℕ) : Poly (fun _ _ => x) :=
  ⟨x,fun M w => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)⟩

lemma add (a : Poly f) (b : Poly g) : Poly (fun M w => f M w + g M w) := by
  obtain ⟨r,h⟩ := a
  obtain ⟨s,k⟩ := b
  refine ⟨max r s + 1,fun M w => ?_⟩
  have u := (h M w).trans (Nat.pow_le_pow_right (by omega) (le_max_left r s))
  have v := (k M w).trans (Nat.pow_le_pow_right (by omega) (le_max_right r s))
  apply (Nat.add_le_add u v).trans
  rw [← two_mul,pow_succ']
  exact Nat.mul_le_mul_right _ (by omega)

lemma mul (a : Poly f) (b : Poly g) : Poly (fun M w => f M w * g M w) := by
  obtain ⟨r,h⟩ := a
  obtain ⟨s,k⟩ := b
  exact ⟨r+s,fun M w => by rw [pow_add];exact Nat.mul_le_mul (h _ _) (k _ _)⟩

lemma pow (a : Poly f) (k : ℕ) : Poly (fun M w => f M w ^ k) := by
  obtain ⟨r,h⟩ := a
  exact ⟨r*k,fun M w => by rw [pow_mul];exact Nat.pow_le_pow_left (h _ _) _⟩

lemma grows : Poly (fun M _ => growth M) := (const 1).add (left.add left)

lemma collar (d n : ℕ) : Poly (fun M _ => collarW d M n) := by
  induction n with
  | zero => exact const 0
  | succ n ih => exact ((const _).mul (left.mul (grows.pow _))).add ih

lemma comparison (n : ℕ) : Poly (fun M _ => compareW n M) :=
  ((const _).mul (grows.pow _)).add (collar _ _)

lemma stack (n D : ℕ) : Poly (fun M w => stackW (n+1) M (bulk n M w) (localCost n D)) :=
  (((const 2).mul (left.add (const 1))).pow _).mul
    ((((const 2).mul ((grows.pow _).mul right)).mul (const _)).add (const _))

lemma size (n D : ℕ) : Poly (fun M w => width n M w D) :=
  ((comparison _).mul right).add (stack _ _)

lemma joint_size (n D : ℕ) : Poly (fun M w => jointWidth n M w D) := right.mul (size _ _)
lemma joint_range (n D : ℕ) : Poly (fun M w => jointRange n M w D) :=
  (left.add (const 1)).add (right.mul ((const _).mul (size _ _)))

end Poly

theorem polynomial (n D : ℕ) : ∃ e : ℕ, ∀ M w,
    jointWidth n M w D ≤ (M+w+2)^e ∧ jointRange n M w D ≤ (M+w+2)^e := by
  obtain ⟨e,h⟩ := (Poly.joint_size n D).add (Poly.joint_range n D)
  exact ⟨e,fun M w => ⟨(Nat.le_add_right _ _).trans (h M w),(Nat.le_add_left _ _).trans (h M w)⟩⟩

/-- Ordered tuples with repetitions, using the actual augmented differential. -/
theorem position_fill (n D : ℕ) : ∃ C e : ℕ, ∀ (I : Type) (M w : ℕ) (z : I →₀ Raw ℕ),
    Pack I (Source n M) (allot w D) z → (∀ i, boundary ℕ (z i)=0) →
    ∃ v : I →₀ Raw ℕ, (∀ i, boundary ℕ (v i)=z i) ∧ v.support ⊆ z.support ∧
      Pack I (Source (n+1) ((M+w+2)^e)) (allot ((M+w+2)^e) C) v := by
  obtain ⟨e,h⟩ := polynomial n D
  refine ⟨incidence n D,e,?_⟩
  intro I M w z b a
  obtain ⟨v,d,k,r⟩ := family b a
  refine ⟨v,d,k,((r.raise (allot_le (h _ _).1 le_rfl)).relax ?_)⟩
  intro q u
  exact ⟨u.1,fun _ g => (u.2 _ g).trans (h _ _).2⟩

end FiniteOrderTools.Paths.Cube
