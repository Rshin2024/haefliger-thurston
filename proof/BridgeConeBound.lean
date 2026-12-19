import BridgeConeRows

/-! A fixed allowance for the local contraction. This allowance
does not depend on the order of the Fourier approximation. -/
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

variable {Y : Matrix (shape G) l} {b' : Mark Y} {A : Contraction b'}
    (L' : R.Local A V p) (room : R.Room p)


namespace Local
include L'

lemma centered_ground (e : R.word k false true n z) :
    R.batch (united V) (rank l) fresh (k+1) true (n+1) (H A (ground J z)) := by
  rw [H_ground]
  have t : R.small k (n+1) (cone 1 z) :=
    (Terms.single e.cone).enlarge (R.price.one _)
  exact (ground_batch V l t).add (e.zsmul_ground (L'.root _) b'.low0)

include room

lemma centered_up (a : n+1 ≤ p) (e : R.centered V l k n y') :
    R.batch (united V) (rank l) fresh (k+correctionCost p) true (n+2) (H A (suspend y')) := by
  have v := L'.H_one (by omega) e
  have w := ground_batch V l (L'.apply_compare room a v).cone
  rw [H_up]
  exact (w.sub ((suspend_batch v).inc (by omega))).inc (by unfold correctionCost;omega)

theorem contraction_bound {x : Col (Option J) G} (a : n ≤ p)
    (e : R.slot (united V) (rank l) fresh k true n x) :
    R.batch (united V) (rank l) fresh (k+correctionCost p) true (n+1) (H A x) := by
  obtain ⟨j,y,m,v,u,t,rfl⟩ := e
  cases j with
  | none =>
    rw [rank,zero_add] at t
    subst n
    exact (L'.centered_ground u).inc (by unfold correctionCost;omega)
  | some j =>
    rw [rank] at t
    have g : R.centered V l k (l j+m) (single j y) := ⟨j,y,m,v,u,rfl,rfl⟩
    rw [←suspend_val,show n+1=l j+m+2 by omega]
    exact L'.centered_up room (by omega) g

end Local
end Scale
end HaefligerThurston.Wall.Tuples.Bridge
