import FiniteDirect.DirectSpheres
import FiniteDirect.RankOne

/-!
# Direct transfer from the first homology of finite-order transport

The only homological input is vanishing for the compact Euclidean
transport problem in degree one. This file introduces no hypothesis
on a germ comparison, a homotopy group or a manifold classifier.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools
open FiniteGerms
open scoped Topology

theorem direct_at_origin (n : ℕ) (hn : 0 < n) (hv : JointVanishing n) :
    ∀ i : ℕ, i ≤ n+1 → Subsingleton (π_ i (Framed n) (basepoint n)) := by
  rcases Nat.eq_or_lt_of_le hn with h|h
  · subst n
    exact direct_from_one 1 (by decide) hv rank_one_loop
  · exact direct_above_one n h hv

theorem all_frames (n : ℕ) (hn : 0 < n) (hv : JointVanishing n)
    (y : Framed n) (i : ℕ) (hi : i ≤ n+1) : Subsingleton (π_ i (Framed n) y) :=
  (Direct.rim_null hn (direct_at_origin n hn hv)).all_points y i hi

end FiniteOrderTools

namespace FiniteQuestion

open FiniteOrderTools

theorem transfer (h : ∀ n : ℕ, 0 < n → JointVanishing n) : Connectivity :=
  fun n hn => all_frames n hn (h n hn)

theorem extend (h : ∀ n : ℕ, 0 < n → JointVanishing n) : Extension :=
  fun n hn _ hi =>
    (Direct.rim_null hn (direct_at_origin n hn (h n hn))).fills hi

end FiniteQuestion
