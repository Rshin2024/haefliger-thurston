import Ortho.Fiber

/-!
# A pointed left homotopy inverse on the path fibers

First follow the motion of the starting point, then apply the current
stage of the motion to every point of the seedal path.
-/
noncomputable section
namespace RegularityProfile.Ortho
open scoped Topology unitInterval
open HaefligerThurston.Geometric.OrthoReduction (clip clip_val clip_zero clip_one join join_start join_end join_zero join_fixed join_map join_cont)
variable [Regularity] {n : ℕ}

def moved (q : I × Framed n) (t : I) := motion n (q.2.val.2 t) q.1

lemma meet (q : I × Framed n) : route n q.2.val.1 q.1 = moved q 0 := by
  rw [moved,q.2.property.1]
  rfl

def advance (n : ℕ) : C(I × Framed n,C(I,BGL n)) := by
  let c : C((I × Framed n) × I,BGL n) :=
    ⟨fun z => join z.1.1 (route n z.1.2.val.1) (moved z.1) z.2,by
      refine join_cont (X := I × Framed n) (Y := BGL n) (s:=Prod.fst) (u:=fun q => route n q.2.val.1)
        (v:=moved) continuous_fst ?_ ?_ meet
      · exact ((route n).continuous.comp continuous_fst.snd.subtype_val.fst).eval continuous_snd
      · exact ((motion n).continuous.comp
          (continuous_fst.snd.subtype_val.snd.eval continuous_snd)).eval continuous_fst.fst⟩
  exact c.curry

lemma advance_apply (q : I × Framed n) (t : I) :
    advance n q t = join q.1 (route n q.2.val.1) (moved q) t := rfl

lemma advance_start (q : I × Framed n) : advance n q 0 = normalBundle n q.2.val.1 :=
  (join_start q.1 (route n q.2.val.1) (moved q)).trans (route_zero _)

lemma advance_end (q : I × Framed n) : advance n q 1 = vertex n := by
  rw [advance_apply,join_end,moved,q.2.property.2,motion_vertex]

lemma advance_zero (z : Framed n) : advance n (0,z) = z.val.2 :=
  ContinuousMap.ext fun t =>
    (join_zero _ _ (meet ((0:I),z)) t).trans (motion_zero _)

lemma advance_one (z : Framed n) :
    advance n (1,z) = prepend n (toOrthogonal n z) := by
  have e : moved ((1:I),z) = liftTail (toOrthogonal n z) :=
    funext fun _ => motion_one _
  exact ContinuousMap.ext fun t => congrArg (fun f => join 1 (route n z.val.1) f t) e

lemma advance_fixed (n : ℕ) (s : I) : advance n (s,basepoint n) = (basepoint n).val.2 :=
  ContinuousMap.ext fun t =>
    join_fixed s (u:=route n (seed n)) (v:=moved (s,basepoint n))
      (route_seed n) (fun _ => motion_vertex n s) t

def leftHomotopy (n : ℕ) : (ContinuousMap.id (Framed n)).HomotopyRel
    ((toLinear n).comp (toOrthogonal n)) {basepoint n} where
  toFun q := ⟨(q.2.val.1,advance n q),advance_start q,advance_end q⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_snd.subtype_val.fst.prodMk (advance n).continuous
  map_zero_left z := Subtype.ext (Prod.ext rfl (advance_zero z))
  map_one_left z := Subtype.ext (Prod.ext rfl (advance_one z))
  prop' := by
    rintro s _ rfl
    exact Subtype.ext (Prod.ext rfl (advance_fixed n s))

end RegularityProfile.Ortho
