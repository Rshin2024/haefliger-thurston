import BridgeBatch

/-! Counting the internal cone coefficients. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {m n k p r q v : ℕ} {i : I} {j : J}
    {a b c u : G} {d f : Bool}

namespace Scale
variable {R : Scale G} {z y : Normal G} {o : Bool}
    {L T : Set G}

variable {x x' : Col I G} {y' : Col J G} {S : Tags I} {V : Tags J}
    {τ : I → Bool} {η : J → Bool}


def Room (R : Scale G) (p : ℕ) := 2^p ≤ R.price.w 0
lemma Room.available (e : R.Room p) (a : n ≤ p) (k : ℕ) : 2^n ≤ R.price.w k :=
  (Nat.pow_le_pow_right (by decide) a).trans (e.trans (R.price.mono (Nat.zero_le _)))

lemma Room.faces (e : R.Room p) (a : n ≤ p) (k : ℕ) : n+1 ≤ R.price.w k :=
  Nat.lt_two_pow_self.trans_le (e.available a k)

def small (R : Scale G) (k n : ℕ) := Terms (R.word k false true n) (R.price.w k)

lemma small.inc (a : R.small k n z) (e : k ≤ r) : R.small r n z :=
  (Terms.relax a (fun _ w => word.inc w e)).enlarge (R.price.mono e)

lemma small.cone (a : R.small k n z) :
    R.small k (n+1) (HaefligerThurston.Refinement.Tuples.cone 1 z) :=
  Terms.change a _ (fun _ w => word.cone w)

lemma small.mul_right (a : R.small k n z) (b : R.word k f true m y)
    (e : R.Room p) (t : n+m ≤ p) : R.small (k+1) (n+m) (z*y) := by
  have q := Terms.map a (AddMonoidHom.mulRight y) (m:=2^(n+m))
    (Q:=R.word (k+1) false true (n+m)) (fun _ w => word.mul w (word.lower b (by simp)))
  exact q.enlarge ((Nat.mul_le_mul_left _ (e.available t _)).trans (R.price.times k))

def Reads (R : Scale G) (S : Tags I) (h : I → ℕ) (p v : ℕ) (f : I → Normal G) :=
  ∀ k i, h i ≤ p → S.ok k i → R.small (k+v) (h i) (f i)

lemma Reads.compute {f : I → Normal G} (c : R.Reads S h p v f)
    (e : R.Room p) (q : n ≤ p) (a : R.batch S h τ k true n x) :
    R.small (k+v+2) n (read f x) := by
  have t : Terms (R.word (k+v+1) false true n)
      (R.price.w k * R.price.w (k+v+1)) (read f x) := by
    apply Terms.map a
    rintro _ ⟨i,b,j,r,w,u,rfl⟩
    rw [read_single,←u]
    exact (c k i (by omega) r).mul_right (w.inc (Nat.le_add_right _ v)) e (by omega)
  exact (t.relax (fun _ w => w.inc (Nat.le_succ _))).enlarge
    ((Nat.mul_le_mul_right _ (R.price.mono (show k ≤ k+v+1 by omega))).trans (R.price.times _))

end Scale
end HaefligerThurston.Wall.Tuples.Bridge
