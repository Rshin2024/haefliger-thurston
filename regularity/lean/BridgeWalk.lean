import BridgePins

/-! A symmetric walk made of directed links used either way.
The length counts links, including any loops. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open scoped Classical
variable {D : Type} {R : D → D → Prop} {u v y z : D} {n m k : ℕ}

inductive Walk (R : D → D → Prop) : D → D → ℕ → Prop
  | nil (x : D) : Walk R x x 0
  | next {x y z n} (edge : R x y ∨ R y x) (tail : Walk R y z n) : Walk R x z (n+1)

namespace Walk

lemma append (a : Walk R u v n) (b : Walk R v y m) : Walk R u y (n+m) := by
  induction a with
  | nil => rw [zero_add];exact b
  | next e _ ih => rw [Nat.succ_add];exact .next e (ih b)

lemma reverse (a : Walk R u v n) : Walk R v u n := by
  induction a with
  | nil x => exact .nil x
  | next e _ ih => exact ih.append (.next e.symm (.nil _))

def same (R : D → D → Prop) (u v : D) := ∃ n, Walk R u v n

lemma same_refl (R : D → D → Prop) (u : D) : same R u u := ⟨0,.nil _⟩

lemma same_symm (a : same R u v) : same R v u := by
  obtain ⟨n,p⟩ := a
  exact ⟨n,p.reverse⟩

lemma same_trans (a : same R u v) (b : same R v y) : same R u y := by
  obtain ⟨n,p⟩ := a
  obtain ⟨m,q⟩ := b
  exact ⟨_,p.append q⟩

def representative (R : D → D → Prop) (u : D) :=
  (show ∃ z, same R u z from ⟨u,same_refl R u⟩).choose

lemma nearby (R : D → D → Prop) (u : D) : same R u (representative R u) :=
  (show ∃ z, same R u z from ⟨u,same_refl R u⟩).choose_spec

lemma constant (e : same R u v) : representative R u = representative R v := by
  have t : same R u = same R v := funext fun y => propext
    ⟨same_trans (same_symm e),same_trans e⟩
  have key (p q : D → Prop) (hp : ∃ x,p x) (hq : ∃ x,q x) (e : p=q) :
      hp.choose = hq.choose := by subst q;rfl
  exact key _ _ _ _ t

lemma along (e : R u v) : representative R u = representative R v :=
  constant ⟨1,.next (.inl e) (.nil _)⟩

lemma cut (a : Walk R u v n) (h : k < n) :
    ∃ x y, Walk R u x k ∧ (R x y ∨ R y x) ∧ Walk R y v (n-k-1) := by
  induction a generalizing k with
  | nil => omega
  | @next x y z n e b ih =>
    cases k with
    | zero => exact ⟨x,y,.nil _,e,b⟩
    | succ k =>
      obtain ⟨p,q,l,g,f⟩ := ih (show k < n by omega)
      exact ⟨p,q,.next e l,g,by rwa [Nat.succ_sub_succ_eq_sub]⟩

end Walk
end HaefligerThurston.Wall.Tuples.Bridge
