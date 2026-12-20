import FirstOrder.Base
import TransportCore.PlaceComplex

noncomputable section
namespace HTFirst
open FiniteOrderTools.Placement.Linear

def X (n : ℕ) (I : Type) : Model where
  obj := Arr n I
  base := base n I
  vertex := vertex
  pull x u := pull u x
  identity := pull_id
  base_pull := pull_base
  comp x u v := pull_comp u v x

end HTFirst
