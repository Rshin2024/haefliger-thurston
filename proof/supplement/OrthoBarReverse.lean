import OrthoBarLeft

/-!
# Cancelling the projected change of starting point

The path in BGL, when projected back to BO, is a loop. Use an auxiliary
inverse which inserts the reverse loop before the given path. Its
composite with projection then inserts a path followed by its reverse.
-/
noncomputable section
namespace HaefligerThurston.Geometric.OrthoBar
open scoped Topology unitInterval

variable {n : ℕ}

def around (z : OrthogonalFiber n) (t : I) : BO n :=
  reduction n (route n z.val.1 t)

lemma around_cont (n : ℕ) : Continuous (fun p : OrthogonalFiber n × I => around p.1 p.2) :=
  (reduction n).continuous.comp
    (((route n).continuous.comp continuous_fst.subtype_val.fst).eval continuous_snd)

lemma around_start (z : OrthogonalFiber n) : around z 0 = classifier n z.val.1 := by
  rw [around,route_zero]
  rfl

lemma around_end (z : OrthogonalFiber n) : around z 1 = classifier n z.val.1 := by
  rw [around,route_one,retraction]

lemma around_point (n : ℕ) (t : I) : around (orthogonalPoint n) t = pole n :=
  (congrArg (reduction n) (route_origin n t)).trans (reduction_vertex n)

def retreat (q : I × OrthogonalFiber n) (t : I) := around q.2 (clip (q.1.val - t.val))

lemma retreat_start (q : I × OrthogonalFiber n) : retreat q 0 = around q.2 q.1 := by
  rw [retreat,show (0:I).val = 0 from rfl,sub_zero,clip_val]

lemma retreat_meet (q : I × OrthogonalFiber n) : retreat q q.1 = q.2.val.2 0 := by
  rw [retreat,sub_self,clip_zero,around_start,q.2.property.1]

def detour (n : ℕ) : C(I × OrthogonalFiber n,C(I,BO n)) := by
  let c : C((I × OrthogonalFiber n) × I,BO n) :=
    ⟨fun p => join p.1.1 (retreat p.1) p.1.2.val.2 p.2,by
      refine join_cont (s:=Prod.fst) (u:=retreat) (v:=fun q => q.2.val.2)
        continuous_fst ?_ ?_ retreat_meet
      · have cc : Continuous clip := continuous_projIcc (h:=zero_le_one)
        exact (around_cont n).comp (continuous_fst.snd.prodMk
          (cc.comp (continuous_fst.fst.subtype_val.sub continuous_snd.subtype_val)))
      · exact continuous_fst.snd.subtype_val.snd.eval continuous_snd⟩
  exact c.curry

lemma detour_start (q : I × OrthogonalFiber n) : detour n q 0 = around q.2 q.1 :=
  (join_start q.1 (retreat q) q.2.val.2).trans (retreat_start q)

lemma detour_end (q : I × OrthogonalFiber n) : detour n q 1 = pole n :=
  (join_end q.1 (retreat q) q.2.val.2).trans q.2.property.2

lemma detour_fixed (n : ℕ) (s t : I) : detour n (s,orthogonalPoint n) t = pole n :=
  join_fixed s (u:=retreat (s,orthogonalPoint n)) (v:=(orthogonalPoint n).val.2)
    (fun _ => around_point _ _) (fun _ => rfl) t

def corrected (n : ℕ) : C(OrthogonalFiber n,OrthogonalFiber n) where
  toFun z := ⟨(z.val.1,detour n (1,z)),
    (detour_start ((1:I),z)).trans (around_end z),detour_end _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.fst.prodMk
      ((detour n).continuous.comp (continuous_const.prodMk continuous_id))

lemma corrected_fixed (n : ℕ) : corrected n (orthogonalPoint n) = orthogonalPoint n :=
  Subtype.ext (Prod.ext rfl (ContinuousMap.ext fun t => detour_fixed n 1 t))

end HaefligerThurston.Geometric.OrthoBar
