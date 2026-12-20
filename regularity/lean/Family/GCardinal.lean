import Family.GCenter
import Family.GClassify
import Family.GSpaceUpper
import FiniteDirect.CylinderFinal
import Disproof.GCardinalLift
import Disproof.GShellSum

/-! # The first nonzero homotopy group has cardinality continuum -/
noncomputable section
namespace HTFamily.G
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms
open FiniteTransport.Box FiniteDirect.Recovery Cardinal HTNegative.Reverse
open scoped Topology

private theorem class_lower [FiniteDirect.Regularity] {n k : ℕ} (y : Framed n)
    (h₀ : Subsingleton (π_ 0 (Framed n) y))
    (h : ManyCycles (obj (center n)) k)
    (lower : ∀ j ≤ k, FiniteDirect.Recovery.Fill n j) :
    2 ^ ℵ₀ ≤ #(π_ (k+1) (Framed n) y) := by
  obtain ⟨φ,hφ⟩ := classify_maps (n:=n) (k:=k+1) (by omega) y h₀
  obtain ⟨Φ,hΦ⟩ := FiniteDirect.Recovery.classify n (k+1)
  obtain ⟨c,_,hc⟩ := FiniteDirect.Recovery.Cone.operators (n:=n) (k:=k) lower
  let data (t : FiniteDirect.Recovery.Cell n (k+1)) :
      {u : Fin ((k+1)+2) → FiniteDirect.Recovery.Cell n (k+1) //
        FiniteDirect.Recovery.Matches u} :=
    ⟨FiniteDirect.Recovery.Cone.faces c t,(hc t).matches⟩
  exact cardinal_lift (X := obj (center n)) (m := k) (I := π_ (k+1) (Framed n) y) (h := h)
    (F := fun t => φ (Φ (data t)))
    (L := fun t => shell (FiniteDirect.Recovery.Cone.faces c t))
    (hf := fun t u e => hΦ (data t) (data u) (hφ (Φ (data t)) (Φ (data u)) e))
    (hl := fun z hz => shell_sum (n := n) (k := k) c z hz)

theorem cardinal {d : ℕ} [NeZero d] (h : Many.IndependentFamily d) (x : Space d) :
    #(π_ (2*d+2) (Space d) x) = 2 ^ ℵ₀ := by
  let _ := reg d
  let y : Framed (2*d) := PlainFiniteHaefliger.fiberHomeo (2*d) x
  have h₀ := (PlainFiniteHaefliger.questionAt_iff (2*d)).mp (through_succ d) y 0 (by omega)
  refine (mk_congr (PlainFiniteHaefliger.homotopyEquivAt (2*d) x (2*d+2))).trans ?_
  exact le_antisymm (upper (2*d) (2*d+2) y)
    (class_lower (k:=2*d+1) y h₀ (origin_cycles h) (filling_range x))

#print axioms cardinal
end HTFamily.G
