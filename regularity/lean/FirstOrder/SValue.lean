import FirstOrder.SInput
import FirstOrder.SPlaces
import FirstOrder.LMatch

noncomputable section
namespace HTFirst.S
open scoped Classical

variable {n p : ℕ} {I D : Type} {Q : I × D → ℝ}

def Track.value (t : Track n I D Q) (X0 : Input n p I D Q) (S : Set ((I × D) × ℕ)) :
    Val n p I :=
  val (p := p) (A.pack (t.place X0.hQ) ((copySome n (t.pick S) (t.pick_fin S)).linear X0.z))

def Input.value (X0 : Input n p I D Q) (u : Site n I D) : Val n p I :=
  if h : Safe Q u then val (p := p) (A.pack (h.place X0.hQ) X0.z) else 0

lemma Input.value_safe (X0 : Input n p I D Q) {u : Site n I D} (h : Safe Q u) :
    X0.value u = val (p := p) (A.pack (h.place X0.hQ) X0.z) := dite_eq_left h

end HTFirst.S

