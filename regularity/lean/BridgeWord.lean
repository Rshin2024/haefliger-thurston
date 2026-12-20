import BridgeScale

/-! The tests on a coefficient simplex. The second flag records
whether every vertex must also be near the group unit. -/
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

structure Good (R : Scale G) (k : ℕ) (f o : Bool) (U : Set G) : Prop where
  close : ∀ a ∈ U, ∀ b ∈ U, R.near k f a b
  localize : o = true → ∀ a ∈ U, R.near k false a 1

def word (R : Scale G) (k : ℕ) (f o : Bool) (n : ℕ) (z : Normal G) :=
  ∃ U, R.Good k f o U ∧ atom U n z

lemma point (R : Scale G) (k : ℕ) (f o : Bool) : R.word k f o 0 1 := by
  refine ⟨{1},⟨?_,?_⟩,[1],rfl,fun _ a => List.mem_singleton.mp a,rfl⟩
  · rintro a ha b hb
    rw [Set.mem_singleton_iff.mp ha,Set.mem_singleton_iff.mp hb]
    exact tag (R.unit _) _
  · rintro _ a ha
    rw [Set.mem_singleton_iff.mp ha]
    exact R.weak (R.unit _)

lemma Good.inc (u : R.Good k f o L) (e : k ≤ r) : R.Good r f o L :=
  ⟨fun a b c d => R.mono e (u.close a b c d),fun g a b => R.mono e (u.localize g a b)⟩

lemma Good.lower (u : R.Good k d o L) (e : f=true → d=true) : R.Good k f o L :=
  ⟨fun a b c t => soften e (u.close a b c t),u.localize⟩

lemma Good.actor (u : R.Good k f o L) (e : a ∈ L) : R.near k true a a :=
  R.self (u.close _ e _ e)

lemma word.level (a : R.word k f o n z) : z ∈ HaefligerThurston.Refinement.Tuples.level G n := by
  obtain ⟨_,_,_,w,_,rfl⟩ := a
  exact simplex_grade w

lemma word.inc (u : R.word k d o n z) (e : k ≤ r) : R.word r d o n z := by
  obtain ⟨_,a,b⟩ := u
  exact ⟨_,a.inc e,b⟩

lemma word.lower (u : R.word k d o n z) (e : f=true → d=true) : R.word k f o n z := by
  obtain ⟨_,a,b⟩ := u
  exact ⟨_,a.lower e,b⟩

lemma word.ordinary (u : R.word k d o n z) : R.word k d false n z := by
  obtain ⟨_,a,b⟩ := u
  exact ⟨_,⟨a.close,by simp⟩,b⟩

lemma word.boundary (u : R.word k d o n z) :
    Terms (R.word k d o (n-1)) (n+1) (HaefligerThurston.Refinement.Tuples.d G z) := by
  cases n with
  | zero => rw [d_bottom u.level];exact Terms.empty
  | succ n =>
    obtain ⟨_,c,b⟩ := u
    exact (d_limited b).relax fun _ a => ⟨_,c,a⟩

end Scale
end HaefligerThurston.Wall.Tuples.Bridge
