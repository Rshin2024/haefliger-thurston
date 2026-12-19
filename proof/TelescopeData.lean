import TelescopePlace

/-! Direct sum of all levels and all shifted comparison sources.
Every individual column is a finite integral sum. -/
noncomputable section
namespace HaefligerThurston.Telescope
open Wall Paths Refinement Finsupp
variable {A M I J K : Type} [Ring A] [AddCommGroup M] {D : DGA A}
    {L : Shape D} {h : I → ℕ} {l : J → ℕ} {n m r : ℕ}
    {X : Matrix L h} {Y : Matrix L l} {x : I →₀ A} {v : I →₀ M}

structure Ladder {A : Type} [Ring A] {D : DGA A} (L : Shape D) where
  basis : ℕ → Type
  height : ∀ n, basis n → ℕ
  matrix : ∀ n, Matrix L (height n)
  arrow : ∀ n, Arrow (matrix (n+1)) (matrix n)

namespace Ladder
variable (S : Ladder L)

inductive Index (S : Ladder L) where
  | level (n : ℕ) (i : S.basis n)
  | shift (n : ℕ) (i : S.basis (n+1))

def degree : S.Index → ℕ
  | .level n i => S.height n i
  | .shift n i => S.height (n+1) i + 1

def time : S.Index → ℕ
  | .level n _ => n
  | .shift n _ => n

abbrev includeAt (n : ℕ) : (S.basis n →₀ M) →+ (S.Index →₀ M) :=
  place (Index.level n)
abbrev suspend (n : ℕ) : (S.basis (n+1) →₀ M) →+ (S.Index →₀ M) :=
  place (Index.shift n)

def row : S.Index → S.Index →₀ A
  | .level n i => S.includeAt n ((S.matrix n).row i)
  | .shift n i => single (.level (n+1) i) 1 -
      S.includeAt n ((S.arrow n).row i) - S.suspend n ((S.matrix (n+1)).row i)

lemma include_grade (n : ℕ) {y : S.basis n →₀ A} (e : y ∈ graded L (S.height n) m) :
    S.includeAt n y ∈ graded L S.degree m :=
  place_grade (r:=0) (fun _ => rfl) e

lemma suspend_grade (n : ℕ) {y : S.basis (n+1) →₀ A}
    (e : y ∈ graded L (S.height (n+1)) m) :
    S.suspend n y ∈ graded L S.degree (m+1) :=
  place_grade (r:=1) (fun _ => rfl) e

lemma small : Decreases S.degree S.row := by
  intro u
  cases u with
  | level n i => exact place_low (r:=0) (fun _ => rfl) ((S.matrix n).small i)
  | shift n i =>
    refine AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ ?_ ?_) ?_
    · exact single_low _ (Nat.lt_succ_self _)
    · exact depth (S.include_grade n ((S.arrow n).deg i))
    · exact place_low (r:=1) (fun _ => rfl) ((S.matrix (n+1)).small i)

lemma homogeneous : Weights L S.degree S.row := by
  intro u
  cases u with
  | level n i => exact S.include_grade n ((S.matrix n).homogeneous i)
  | shift n i =>
    refine AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ ?_ ?_) ?_
    · exact single_degree _ _ rfl L.unit
    · exact S.include_grade n ((S.arrow n).deg i)
    · have t := (S.matrix (n+1)).small i
      have e := S.suspend_grade n ((S.matrix (n+1)).homogeneous i)
      by_cases b : S.height (n+1) i = 0
      · rw [b] at t
        rw [low_zero t,map_zero]
        exact AddSubgroup.zero_mem _
      rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr b)] at e
      exact e

end Ladder
end HaefligerThurston.Telescope
