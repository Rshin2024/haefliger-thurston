import OrthoBarReverse

/-!
# Pointed right homotopy inverse
-/
noncomputable section
namespace HaefligerThurston.Geometric.OrthoBar
open scoped Topology unitInterval
variable {n : ℕ}

def backtrack (n : ℕ) : C(I × OrthogonalFiber n,C(I,BO n)) := by
  let c : C((I × OrthogonalFiber n) × I,BO n) :=
    ⟨fun p => join p.1.1 (around p.1.2) (detour n p.1) p.2,by
      refine join_cont (s:=Prod.fst) (u:=fun q => around q.2) (v:=fun q => detour n q)
        continuous_fst ?_ ?_ (fun q => (detour_start q).symm)
      · exact (around_cont n).comp (continuous_fst.snd.prodMk continuous_snd)
      · exact ((detour n).continuous.comp continuous_fst).eval continuous_snd⟩
  exact c.curry

lemma backtrack_start (q : I × OrthogonalFiber n) :
    backtrack n q 0 = classifier n q.2.val.1 :=
  (join_start q.1 (around q.2) (detour n q)).trans (around_start q.2)

lemma backtrack_end (q : I × OrthogonalFiber n) : backtrack n q 1 = pole n :=
  (join_end q.1 (around q.2) (detour n q)).trans (detour_end _)

lemma backtrack_zero (z : OrthogonalFiber n) : backtrack n (0,z) = z.val.2 := by
  apply ContinuousMap.ext
  intro t
  exact (join_zero (around z) (detour n (0,z)) (detour_start ((0:I),z)).symm t).trans
    (join_zero (retreat ((0:I),z)) z.val.2 (retreat_meet ((0:I),z)) t)

lemma backtrack_one (z : OrthogonalFiber n) :
    backtrack n (1,z) = (toOrthogonal n (toLinear n (corrected n z))).val.2 := by
  have e : reduction n ∘ liftTail (corrected n z) = (detour n (1,z) : I → BO n) :=
    funext fun _ => retraction _
  apply ContinuousMap.ext
  intro t
  change _ = reduction n (prepend n (corrected n z) t)
  rw [prepend_apply,join_map (reduction n),e]
  rfl

lemma backtrack_fixed (n : ℕ) (s : I) :
    backtrack n (s,orthogonalPoint n) = (orthogonalPoint n).val.2 :=
  ContinuousMap.ext fun t =>
    join_fixed s (u:=around (orthogonalPoint n)) (v:=detour n (s,orthogonalPoint n))
      (around_point n) (detour_fixed n s) t

def alternative (n : ℕ) : C(OrthogonalFiber n,Framed n) :=
  (toLinear n).comp (corrected n)

lemma alternative_fixed (n : ℕ) : alternative n (orthogonalPoint n) = basepoint n := by
  rw [alternative,ContinuousMap.comp_apply,corrected_fixed,toLinear_point]

def rightAuxiliary (n : ℕ) : (ContinuousMap.id (OrthogonalFiber n)).HomotopyRel
    ((toOrthogonal n).comp (alternative n)) {orthogonalPoint n} where
  toFun q := ⟨(q.2.val.1,backtrack n q),backtrack_start q,backtrack_end q⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_snd.subtype_val.fst.prodMk (backtrack n).continuous
  map_zero_left z := Subtype.ext (Prod.ext rfl (backtrack_zero z))
  map_one_left z := Subtype.ext (Prod.ext rfl (backtrack_one z))
  prop' := by
    rintro s _ rfl
    exact Subtype.ext (Prod.ext rfl (backtrack_fixed n s))

end HaefligerThurston.Geometric.OrthoBar
