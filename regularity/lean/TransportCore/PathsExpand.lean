import TransportCore.PathsOperators

/-!
# Expansion along all descending matrix paths

The depth cutoff is computable from the degree of the starting object.
All sums are genuinely finite and there is no bound on the set of objects.
-/

noncomputable section
namespace FiniteOrderTools.Paths
open Wall Refinement Finsupp

variable {I K M V A : Type} [AddCommGroup M] [AddCommGroup V] [Ring A]
  {D : DGA A} {L : Shape D} {h : I → ℕ}

/-- The right module is concentrated on visible vertices. -/
structure Visible (X : Matrix L h) (keep : I → Prop) : Prop where
  bottom : ∀ i, h i = 0 → keep i
  edge : ∀ {i j}, j ∈ (X.row i).support → keep i → keep j
  aug : ∀ i, keep i → h i = 1 → ∑ j ∈ (X.row i).support, D.e (X.row i j) = 0

lemma descending (X : Matrix L h) {P : I → Prop}
    (step : ∀ i, (∀ j ∈ (X.row i).support, P j) → P i) (i : I) : P i :=
  (measure h).wf.induction i (fun i ih => step i fun j hj => ih j (low_iff.mp (X.small i) j hj))

lemma each_sum {B : Type} [AddCommGroup B] (v : I →₀ M) (f : (I →₀ M) →+ B) :
    f v = ∑ j ∈ v.support, f (single j (v j)) := by
  have e := congrArg f (Finsupp.sum_single v)
  rw [Finsupp.sum,map_sum] at e
  exact e.symm

namespace Alphabet

variable (E : Alphabet L K) (X : Matrix L h)

def iterate : ℕ → I → M →+ Chain I K M
  | 0,i => root K i
  | n+1,i => if h i = 0 then root K i else
    ∑ j ∈ (X.row i).support, (E.prepend i (X.row i j)).comp (iterate n j)

lemma iterate_succ (n : ℕ) (i : I) :
    E.iterate (M:=M) X (n+1) i = if h i = 0 then root K i else
     ∑ j ∈ (X.row i).support, (E.prepend i (X.row i j)).comp (E.iterate X n j) := by
  rw [iterate]

lemma iterate_stable (n : ℕ) (i : I) (hi : h i ≤ n) :
    E.iterate (M:=M) X (n+1) i = E.iterate X n i := by
  induction n generalizing i with
  | zero => simp [iterate,show h i = 0 by omega]
  | succ n ih =>
    rw [E.iterate_succ,E.iterate_succ X n i]
    split
    · rfl
    · apply Finset.sum_congr rfl
      intro j hj
      have e := low_iff.mp (X.small i) j hj
      rw [ih j (by omega)]

def expand (i : I) : M →+ Chain I K M := E.iterate X (h i) i

def paths : (I →₀ M) →+ Chain I K M := liftAddHom (E.expand X)

lemma paths_single (i : I) (z : M) :
    E.paths X (single i z) = E.expand X i z := liftAddHom_apply_single _ _ _

lemma expand_eq (n : ℕ) (i : I) (hi : h i ≤ n) :
    E.iterate (M:=M) X n i = E.expand X i := by
  induction n,hi using Nat.le_induction with
  | base => rfl
  | succ n e ih => rw [E.iterate_stable _ _ _ e,ih]

lemma expand_zero (i : I) (hi : h i = 0) (z : M) :
    E.expand X i z = root K i z := by rw [expand,hi,iterate]

lemma expand_step (i : I) (hi : h i ≠ 0) (z : M) :
    E.expand X i z = ∑ j ∈ (X.row i).support,
      E.prepend i (X.row i j) (E.expand X j z) := by
  rw [← E.expand_eq X (h i+1) i (by omega),iterate,ite_eq_right hi]
  change AddMonoidHom.eval z (∑ j ∈ (X.row i).support, (E.prepend i (X.row i j)).comp (E.iterate X (h i) j)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [E.expand_eq X _ j (low_iff.mp (X.small i) j hj).le];rfl

lemma expand_post (f : M →+ V) (i : I) (z : M) :
    post I K f (E.expand X i z) = E.expand X i (f z) := by
  induction i using descending X with
  | step i ih =>
    by_cases e : h i = 0
    · rw [E.expand_zero X i e,E.expand_zero X i e,post_root]
    rw [E.expand_step X i e,E.expand_step X i e,map_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [post_prepend,ih j hj]

def insert (i : I) (z : M) : (I →₀ A) →+ Chain I K M :=
  liftAddHom fun j => (AddMonoidHom.eval (E.expand X j z)).comp (E.prepend i)

lemma insert_single (i j : I) (z : M) (a : A) :
    E.insert X i z (single j a) = E.prepend i a (E.expand X j z) := by
  rw [insert,liftAddHom_apply_single];rfl

lemma insert_eq (i : I) (z : M) (a : I →₀ A) :
    E.insert X i z a = ∑ j ∈ a.support, E.prepend i (a j) (E.expand X j z) := by
  rw [each_sum];simp only [E.insert_single]

lemma expand_insert (i : I) (hi : h i ≠ 0) (z : M) :
    E.expand X i z = E.insert X i z (X.row i) := by rw [E.expand_step X i hi,E.insert_eq]

end Alphabet
end FiniteOrderTools.Paths
