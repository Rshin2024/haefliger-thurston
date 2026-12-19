import PairedLocalRate

/-! Input tests are required on a finite succession of vertex sets,
one per degree. The number of increases in the level does not
depend on the size of any of these sets. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Paired
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor Relative
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G} {z : Col (I × J) G}

open Bridge

open Coords
open scoped Classical
variable {i : I} {v u : List G} {a b : G}

open Bridge.Scale
variable {R : Scale G} {S : Tags I} {V : Tags J} {τ : I → Bool}
    {t s : Pin I G}

variable {P Q : Palette I G} {α : Mark Y} {A : Contraction α} {F : Link I J G}
    {W : Total I J G}

variable {T : Set I} {B : Finset (G × G)} {U : Net G}
   (pr : R.Rows S h (fun _ => false) X.row p 0) (room : R.Room p)
   (step : Step X P Q) (permit : Permitted P R S)
   (agree : Matched h l F n Q) (ready : Ready X A F n)
   (bound : Bound R S V h l F Q n k)

variable (localB : R.Local A V p) (fine : WalkFine R)


include pr room step permit agree ready bound localB fine in
lemma successor_bound (e : n < p) :
    Bound R S V h l (next X A n F P.P.f) P (n+1) (formulaCost p k) := by
  constructor
  intro i ti v a b d
  rw [next,extend_norm _ _ b,recipe]
  split
  · exact formula_bound pr room step permit agree ready bound localB fine ti a b d e
  · exact Terms.empty

namespace Net
def accepted (R : Scale G) (S : Tags I) (T : Set I) (U : Net G)
    (B : Finset (G × G)) (n : ℕ) :=
  ∀ i ≤ n, Permitted (((fun v : Net G => v.next B)^[i] U).paint T) R S

def allowance (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => formulaCost p (allowance p m)

variable (contains : Contains X T B)
include pr room localB fine contains

theorem build_bound (e : n < p) (t : accepted R S T U B n) :
    Bound R S V h l (build X A B n U) (U.paint T) (n+1) (allowance p (n+1)) := by
  induction n generalizing U with
  | zero =>
    rw [build_rule,preceding,show U.choose = (U.paint T).P.f from rfl]
    exact successor_bound pr room (U.compatible B contains) (t _ le_rfl)
      (matched_zero h l _) (ready_zero X A) (empty_bound R S V h l _) localB fine e
  | succ n ih =>
    have t' : accepted R S T (U.next B) B n := by
      intro r w
      exact t (r+1) (Nat.succ_le_succ w)
    rw [build_rule,preceding,show U.choose = (U.paint T).P.f from rfl]
    exact successor_bound pr room (U.compatible B contains) (t 0 (Nat.zero_le _))
      (paired X A B (U.next B) contains n) (holds X A B (U.next B) n)
      (ih (by omega) t') localB fine e

end Net
end HaefligerThurston.Wall.Tuples.Paired
