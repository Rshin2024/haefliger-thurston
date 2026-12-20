import Range.MInduction
import Range.CTransfer
import FiniteDirect.RecoveryExtractNull
import FiniteDirect.DirectSpheres

/-!
# From the geometric step to integral homology and homotopy through the strict range

Both the continuous family complex and the jointly differentiable
transport complex are compared with their ordinary integral simplicial
homology. The space used for the conclusion has its own independent
definition in FiniteDirect.PlainQuestion.
-/
noncomputable section
namespace HTRange
open FiniteOrderTools Critical.Component FiniteTransport
open CategoryTheory.Limits
open scoped Topology

def plots (n r : ℕ) : Strip.Obj where
  simplex := Plot (E n) r
  pull u x := x.pull u
  pull_id x := x.pull_id
  pull_comp u v x := (x.pull_comp u v).symm

private def attachSupport (n r : ℕ) :
    Strip.Map (plots n r) (strip (X n r Set.univ)) where
  app z := ⟨z, by
    obtain ⟨R,hR⟩ := (show Plot (E n) r _ from z).regular.support
    exact ⟨_, isCompact_closedBall 0 R, Set.subset_univ _, hR⟩⟩
  natural _ _ := rfl

private def omitSupport (n r : ℕ) :
    Strip.Map (strip (X n r Set.univ)) (plots n r) where
  app z := z.val
  natural _ _ := rfl

theorem plot_consequence {n r p : ℕ}
    (h : ∀ j : ℕ, j ≤ p → Fill (X n r Set.univ) j) :
    ∀ k : ℕ, 0 < k → k ≤ p →
      IsZero ((source (E n) r).homology (ModuleCat.of ℤ ℤ) k) := by
  have H : Strip.Acyclic (strip (X n r Set.univ)) p := strip_of_fill fun j _ hj => h j hj
  exact ((plots n r).acyclic_iff p).mp
    (H.retract (attachSupport n r) (omitSupport n r) (fun _ _ => rfl))

def ProjectionStep : Prop :=
  ∀ {n r p : ℕ}, 2 ≤ r → 0 < p → p*(r-1) < n → Lower n r p →
    ∀ (M : Marks) [Nonempty M.B], Kill n r p M

section
variable (geo : ProjectionStep)
include geo

theorem projection_fill (n r p : ℕ) (hr : 2 ≤ r) (hn : p*(r-1)<n) :
    ∀ j : ℕ, j ≤ p → Fill (X n r Set.univ) j :=
  range_from_geometry hr hn (fun _ => geo)

theorem joint_consequence (n r p : ℕ) (hr : 2 ≤ r) (hn : p*(r-1)<n) :
    ∀ k : ℕ, 0 < k → k ≤ p →
      IsZero ((@FiniteTransport.simplicial ⟨r-1⟩ n).homology (ModuleCat.of ℤ ℤ) k) := by
  let _ : FiniteDirect.Regularity := ⟨r-1⟩
  have h : FiniteDirect.order = r := Nat.sub_add_cancel (by omega)
  exact ((FiniteTransport.Box.transports n).acyclic_iff p).mp
    (joint_of_fill (by omega) (projection_fill geo n _ p (by omega) (by rwa [h])))

theorem connectivity_of_geo (n r p : ℕ) (hr : 2 ≤ r) (hn : p*(r-1)<n)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n) (i : ℕ) (hi : i ≤ n+p) :
    Subsingleton (π_ i (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x) := by
  let _ : FiniteDirect.Regularity := ⟨r-1⟩
  have h : FiniteDirect.order = r := Nat.sub_add_cancel (by omega)
  exact framed_of_fill n p (by omega) (by omega)
    (projection_fill geo n _ p (by omega) (by rwa [h])) x i hi

end

end HTRange
