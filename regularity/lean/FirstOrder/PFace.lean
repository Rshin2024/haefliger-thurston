import FirstOrder.PMatrix

/-! One column of the total complex. The horizontal map discards all labels
outside its column, and the vertical differential has the column sign. -/
noncomputable section
namespace HTFirst.Horizontal
open FiniteOrderTools FiniteOrderTools.Assembly FiniteOrderTools.Refinement

variable {T G V : Type} [AddCommGroup G] [AddCommGroup V] (D : Horizontal T)

def hmap (r : ℕ) : (T → G) →+ (T → G) :=
  D.gather.comp (clip {t | D.deg t = r})

def face (L : Slots T G V) (r : ℕ) (x : T → G) : Rows T G :=
  fun j => (if j = r then sign _ r (L.Q.d x) else 0) +
    (if j+1 = r then D.hmap r x else 0)

def Admissible (L : Slots T G V) : Prop :=
  ∀ q, ∀ x ∈ L.Q.chain q, D.gather x ∈ L.Q.chain q

end HTFirst.Horizontal
