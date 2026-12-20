import FirstOrder.Negative
import FiniteDirect.DirectSpheres
import FiniteDirect.RecoveryExtractNull

/-! # Exact sphere extensions at any positive finite differentiability order -/
noncomputable section
namespace FiniteOrders
open FiniteOrderTools
open scoped Topology

def Extends (r n k : ℕ) : Prop :=
  ∀ f : C(↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k+1))) 1),
              @PlainFiniteHaefliger.Framed ⟨r-1⟩ n),
    ∃ g : C(↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin (k+1))) 1),
              @PlainFiniteHaefliger.Framed ⟨r-1⟩ n),
      ∀ z : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (k+1))) 1),
        g ⟨z.val, Metric.sphere_subset_closedBall z.property⟩ = f z

theorem extensions_of_vanishing (r n k : ℕ) (hn : 0 < n)
    (h : ∀ j : ℕ, j ≤ k → ∀ x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n,
      Subsingleton (π_ j (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x)) : Extends r n k := by
  let _ : FiniteDirect.Regularity := ⟨r-1⟩
  let x := PlainFiniteHaefliger.basepoint n
  let e := PlainFiniteHaefliger.fiberHomeo n
  have a : Direct.UpTo (FiniteGerms.Framed n) k :=
    fun j hj => FiniteDirect.Recovery.null_of_plain_pi hn x (h j hj x)
  intro f
  obtain ⟨g,hg⟩ := a.fills (le_refl k) ((⟨e,e.continuous⟩ :
    C(PlainFiniteHaefliger.Framed n,FiniteGerms.Framed n)).comp f)
  refine ⟨(⟨e.symm,e.symm.continuous⟩ :
        C(FiniteGerms.Framed n,PlainFiniteHaefliger.Framed n)).comp g, fun z => ?_⟩
  exact (congrArg e.symm (hg z)).trans (e.symm_apply_apply (f z))

theorem all_spheres_iff (r : ℕ) :
    (∀ n : ℕ, 0 < n → ∀ k : ℕ, k ≤ 2*n → Extends r n k) ↔ AllCodim r := by
  let _ : FiniteDirect.Regularity := ⟨r-1⟩
  constructor
  · intro h n hn x k hk
    rcases Nat.eq_zero_or_pos k with e|hp
    · subst k
      have a : Direct.UpTo (FiniteGerms.Framed n) 0 := by
        intro j hj
        obtain rfl := Nat.eq_zero_of_le_zero hj
        exact FiniteGerms.Front.contract hn
      exact (PlainFiniteHaefliger.homotopyEquivAt n x 0).subsingleton_congr.mpr
        (a.all_points (PlainFiniteHaefliger.fiberHomeo n x) 0 le_rfl)
    rw [← not_nontrivial_iff_subsingleton]
    intro contra
    obtain ⟨f,he⟩ := FiniteDirect.nonextension hp x contra
    exact he (h n hn k hk f)
  · intro h n hn k hk
    exact extensions_of_vanishing r n k hn (fun j hj x => h n hn x j (hj.trans hk))

#print axioms extensions_of_vanishing
#print axioms all_spheres_iff
end FiniteOrders
