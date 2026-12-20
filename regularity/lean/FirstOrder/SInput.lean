import FirstOrder.MIndex
import FirstOrder.AChainDef
import FirstOrder.SBase

noncomputable section
namespace HTFirst.S

structure Input (n p : ℕ) (I D : Type) (Q : I × D → ℝ) where
  hQ : ∀ s, 1 ≤ Q s
  z : (X n (I × D)).A
  cyc : z ∈ (X n (I × D)).complex.cycles p
  fit : z ∈ A.Fits (n := n) Q
  W : (X n (I × (D × Bool))).A
  grade : W ∈ (X n (I × (D × Bool))).grade (p+1)
  Wfit : W ∈ A.Fits (n := n) (fun s : I × (D × Bool) => Q (s.1,s.2.1))
  diag : (X n (I × (D × Bool))).d W =
    (twin n I D).linear z - (twin_branch n I D false).linear z - (twin_branch n I D true).linear z

abbrev Val (n p : ℕ) (I : Type) := (X n I).A ⧸ (X n I).complex.bounds p

def val {n p : ℕ} {I : Type} : (X n I).A →+ Val n p I :=
  QuotientAddGroup.mk' _

lemma val_eq {n p : ℕ} {I : Type} (z w : (X n I).A) :
    val (p := p) z = val (p := p) w ↔ z-w ∈ (X n I).complex.bounds p := by
  exact QuotientAddGroup.eq_iff_sub_mem

end HTFirst.S

