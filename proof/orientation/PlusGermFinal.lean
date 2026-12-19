import PlusGerm
import PlusGermTrack
import PlusGermImage
import PlusGermGL

/-!
# The oriented convention gives the same framed homotopy type

Duplicate the negatively framed vertices and transfer their weights to
the corrected copies. This homotopy keeps every point of the oriented
subspace fixed, even with the face-only convention for realization.
-/
noncomputable section
namespace HaefligerThurston.Geometric.Plus
open scoped Topology unitInterval
variable {n : ℕ}

lemma first_start (z : Framed n) : germTrack n (0,z) = z.val.1 :=
  (germIndices n).travel_zero (coherent_germ (initialFrame z))

lemma first_finish (z : Framed n) :
    germTrack n (1,z) = (forget n (retract n z)).val.1 :=
  (germIndices n).travel_one (positiveOrigin n) (coherent_germ (initialFrame z))

lemma line_start (z : Framed n) (t : I) : lineTrack n ((0,z),t) = z.val.2 t :=
  (linearIndices n).travel_zero (coherent_linear ((chosen z).F t))

lemma line_finish (z : Framed n) (t : I) :
    lineTrack n ((1,z),t) = (forget n (retract n z)).val.2 t :=
  (linearIndices n).travel_one (pole n) (coherent_linear ((chosen z).F t))

/-- Strong deformation from the identity onto the oriented subspace. -/
def deformation (n : ℕ) : (ContinuousMap.id (Framed n)).HomotopyRel
    ((forget n).comp (retract n)) (Set.range (forget n)) where
  toFun p := ⟨(germTrack n p,(lineTrack n).curry p),track_zero p,track_end p⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (germTrack n).continuous.prodMk (lineTrack n).curry.continuous
  map_zero_left z := Subtype.ext (Prod.ext (first_start z) (ContinuousMap.ext (line_start z)))
  map_one_left z := Subtype.ext (Prod.ext (first_finish z) (ContinuousMap.ext (line_finish z)))
  prop' := by
    rintro s _ ⟨z,rfl⟩
    exact Subtype.ext (Prod.ext (germTrack_fixed z s) (ContinuousMap.ext (lineTrack_fixed z s)))

def equivalence (n : ℕ) : ContinuousMap.HomotopyEquiv (Framed n) (Fiber n) where
  toFun := retract n
  invFun := forget n
  left_inv := ⟨(deformation n).toHomotopy.symm⟩
  right_inv := by
    have e : (retract n).comp (forget n) = ContinuousMap.id (Fiber n) :=
      ContinuousMap.ext retract_forget
    rw [e]

#print axioms groupHomeo
#print axioms arrow_clopen
#print axioms square
#print axioms closed_embedding
#print axioms retract_forget
#print axioms retract_point
#print axioms deformation
#print axioms equivalence
#print axioms answer
#print axioms extend

end HaefligerThurston.Geometric.Plus
