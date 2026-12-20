import FiniteDirect.Order
import FiniteDirect.DirectCore
import FiniteDirect.DirectQuestion
import FiniteDirect.GermFill
import FiniteDirect.GermBall

/-!
# Extension without constraints on the basepoint

Use the concrete homeomorphism of the simplex with the round ball.
A map of a sphere is extended with equality at each boundary point.
The zero-dimensional case prescribes both endpoints.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.Direct
open scoped Topology unitInterval
open Hur FiniteGerms

variable {n i : ℕ} {Y : Type} [TopologicalSpace Y]

def UpTo (Y : Type) [TopologicalSpace Y] (r : ℕ) : Prop :=
  ∀ i : ℕ, i ≤ r → ∀ f : C(SphereGlue.Edge i,Y),
    ∃ y, f.Homotopic (ContinuousMap.const _ y)

lemma rim_null (hn : 0 < n)
    (h : ∀ j ≤ n+1, Subsingleton (π_ j (Framed n) (basepoint n))) :
    UpTo (Framed n) (n+1) := by
  intro j hj f
  rcases Nat.eq_zero_or_pos j with e|hp
  · subst j
    exact Front.contract hn f
  exact ⟨basepoint n,Extension.collapse_null hp (h 0 (Nat.zero_le _)) (h j hj)
    (SphereGlue.project j) (project_surjective hp) (project_time_quotient hp)
    (fun e => project_fibers e)
    (fun s t a b => (project_fibers_iff s t).mpr (.inr ⟨a,b⟩)) f⟩

omit [FiniteDirect.Regularity] in
lemma UpTo.all_points {r : ℕ} (h : UpTo Y r) (y : Y) (i : ℕ) (hi : i ≤ r) :
    Subsingleton (π_ i Y y) :=
  Fast.initial_at (r+1) (by omega) y (fun _ e => h _ (Nat.le_of_lt_succ e)) i (by omega)

omit [FiniteDirect.Regularity] in
lemma UpTo.fills {r : ℕ} (h : UpTo Y r) (hi : i ≤ r)
    (f : C(↥(Metric.sphere (0 : Model (i+1)) 1),Y)) :
    ∃ g : C(↥(Metric.closedBall (0 : Model (i+1)) 1),Y),
      ∀ z, g (sphereInclusion i z) = f z := by
  refine ball_extension (fun t => ?_) f
  obtain ⟨y,hy⟩ := h i hi t
  obtain ⟨H⟩ := hy.symm
  exact Closed.Extension.exists_extension (x:=y) t H.toContinuousMap H.apply_zero H.apply_one

end FiniteOrderTools.Direct
