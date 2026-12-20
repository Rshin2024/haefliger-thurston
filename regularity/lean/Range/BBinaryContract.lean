import Range.BBinary
import Range.BCuts
import Range.RContract

/-! The explicit binary homotopy on each clopen factor gives a spatial
contraction, commuting with every mask on the partition. -/
noncomputable section
namespace HTRange.Partition
open FiniteTransport FiniteOrderTools FiniteOrderTools.Placement.Linear

variable {n r p : ℕ} {U : Set (E n)} {ι : Type} [Finite ι]

def binaryData (P : Partition U ι) (M : Marks)
    (low : ∀ i, Assembly.Basis.AcyclicBelow (Z n r M (P.part i)).complex p) :
    R.BinaryData (P.cuts r M) p where
  K i := (zBinary n r M (P.split i)).fill
  grade i _ _ hx := (zBinary n r M (P.split i)).fill_grade
    ((Z n r M U).grade_le _ hx)
  eq := by
    intro i j x hj hle hx
    obtain _ | j := j
    · omega
    have ha : Assembly.Basis.AcyclicBelow (Z n r M (P.part i)).complex (j+1) :=
      fun k hk hkj => low i k hk (hkj.trans_le hle)
    have hm := (zBinary n r M (P.split i)).formula ha hx
    rw [zBinary_left, zBinary_right] at hm
    change _ = x - (P.keep r M {i}).linear x - (P.keep r M ({i} : Set ι)ᶜ).linear x
    rwa [P.keep_singleton, P.keep_singleton_compl]

theorem contract_of (P : Partition U ι) (M : Marks)
    (low : ∀ i, Assembly.Basis.AcyclicBelow (Z n r M (P.part i)).complex p) :
    Nonempty (R.Contract (P.cuts r M) p) :=
  R.nonempty_contract (P.binaryData M low)

end HTRange.Partition
