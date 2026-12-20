import Ortho.Reduction
import Ortho.BarJoin

/-!
# The framed space using the orthogonal normal classifier

The map into BO is the derivative realization followed by reduction.
The two path-fiber maps keep the germ-realization coordinate fixed.
-/
noncomputable section
namespace RegularityProfile.Ortho
open scoped Topology unitInterval
open HaefligerThurston.Geometric.OrthoReduction (clip clip_val clip_zero clip_one join join_start join_end join_zero join_fixed join_map join_cont)
variable [Regularity] {n : ℕ}

def classifier (n : ℕ) : C(BGamma n,BO n) := (reduction n).comp (normalBundle n)

abbrev OrthogonalFiber (n : ℕ) :=
  {z : BGamma n × C(I,BO n) // z.2 0 = classifier n z.1 ∧ z.2 1 = pole n}

abbrev BOFiber (r : ℕ∞) (hr : 1 ≤ r) (n : ℕ) := @OrthogonalFiber ⟨r,hr⟩ n

theorem classifier_recovers (n : ℕ) :
    (normalBundle n).Homotopic ((inclusion n).comp (classifier n)) := by
  exact ⟨{
    toFun := fun p => motion n (normalBundle n p.2) p.1
    continuous_toFun := ((motion n).continuous.comp
      ((normalBundle n).continuous.comp continuous_snd)).eval continuous_fst
    map_zero_left := fun _ => motion_zero _
    map_one_left := fun _ => motion_one _ }⟩

lemma classifier_seed (n : ℕ) : classifier n (seed n) = pole n := by
  rw [classifier,ContinuousMap.comp_apply,normal_seed,reduction_vertex]

def orthogonalPoint (n : ℕ) : OrthogonalFiber n :=
  ⟨(seed n,ContinuousMap.const _ (pole n)),(classifier_seed n).symm,rfl⟩

def route (n : ℕ) : C(BGamma n,C(I,BGL n)) := (motion n).comp (normalBundle n)

lemma route_zero (a : BGamma n) : route n a 0 = normalBundle n a := motion_zero _

lemma route_one (a : BGamma n) : route n a 1 = inclusion n (classifier n a) := motion_one _

lemma route_seed (n : ℕ) (s : I) : route n (seed n) s = vertex n := by
  rw [route,ContinuousMap.comp_apply,normal_seed,motion_vertex]

def toOrthogonal (n : ℕ) : C(Framed n,OrthogonalFiber n) where
  toFun z := ⟨(z.val.1,(reduction n).comp z.val.2),
    congrArg (reduction n) z.property.1,
    (congrArg (reduction n) z.property.2).trans (reduction_vertex n)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine continuous_subtype_val.fst.prodMk ?_
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (reduction n).continuous.comp
      (continuous_fst.subtype_val.snd.eval continuous_snd)

lemma toOrthogonal_point (n : ℕ) :
    toOrthogonal n (basepoint n) = orthogonalPoint n :=
  Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun _ => reduction_vertex n))

def liftTail (z : OrthogonalFiber n) (t : I) := inclusion n (z.val.2 t)

def prepend (n : ℕ) : C(OrthogonalFiber n,C(I,BGL n)) := by
  let u : C(OrthogonalFiber n × I,BGL n) :=
    ⟨fun q => join 1 (route n q.1.val.1) (liftTail q.1) q.2,by
      refine join_cont (X := OrthogonalFiber n) (Y := BGL n) (s:=fun _ => 1) (u:=fun z => route n z.val.1)
        (v:=liftTail) continuous_const ?_ ?_ ?_
      · exact ((route n).continuous.comp continuous_fst.subtype_val.fst).eval continuous_snd
      · exact (inclusion n).continuous.comp (continuous_fst.subtype_val.snd.eval continuous_snd)
      · exact fun z => (route_one _).trans (congrArg (inclusion n) z.property.1.symm)⟩
  exact u.curry

lemma prepend_apply (z : OrthogonalFiber n) (t : I) :
    prepend n z t = join 1 (route n z.val.1) (liftTail z) t := rfl

def toLinear (n : ℕ) : C(OrthogonalFiber n,Framed n) where
  toFun z := ⟨(z.val.1,prepend n z),
    (join_start 1 (route n z.val.1) (liftTail z)).trans (route_zero _),
    (join_end 1 (route n z.val.1) (liftTail z)).trans ((congrArg (inclusion n) z.property.2).trans (inclusion_pole n))⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.fst.prodMk (prepend n).continuous

lemma toLinear_point (n : ℕ) : toLinear n (orthogonalPoint n) = basepoint n :=
  Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t =>
    join_fixed 1 (u:=route n (seed n)) (v:=liftTail (orthogonalPoint n))
      (route_seed n) (fun _ => inclusion_pole n) t))

end RegularityProfile.Ortho
