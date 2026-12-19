import PairedInductiveRate

/-! Linear signed estimates for the lifted cycle and the link.
Only the degree affects the index used in the price function. -/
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

namespace Net
variable (contains : Contains X T B)
include pr room localB fine contains

lemma pair_cost (e : n < p) (t : accepted R S T U B n) (g : U.couple T h n x) :
    R.Big S V h l (allowance p (n+1)+1) (n+1) (build X A B n U x) := by
  have z := build_bound pr room localB fine contains e t
  obtain ⟨i,q,v,w,_,d,r,s',f,rfl⟩ := g
  rw [map_sub]
  have c := (U.paint T).length_eq f
  exact (z.cost _ q _ f.1 r d).sub (z.cost _ q _ f.2.1 s' (by omega))

def charge (p n : ℕ) := allowance p (n+1)+1

theorem lifted_rate (e : n < p) (t : accepted R S T U B n)
    (g : Terms (U.couple T h n) m x) :
    Terms (R.slot (Scale.joint S V) (ht h l) (fun _ => true) (charge p n) false n)
      (m * R.price.w (charge p n)) (raised X A B U n x) ∧
    Terms (R.slot S h (fun _ => false) (charge p n) false (n+1))
      (m * R.price.w (charge p n)) (link X A B U n x) := by
  constructor
  · exact g.map ((forth h).comp (build X A B n U))
      (fun _ w => out_new (pair_cost pr room localB fine contains e t w))
  · exact (g.map (back.comp (build X A B n U))
      (fun _ w => out_old (pair_cost pr room localB fine contains e t w))).neg

end Net
end HaefligerThurston.Wall.Tuples.Paired
