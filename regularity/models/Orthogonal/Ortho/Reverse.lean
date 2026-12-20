import Ortho.Left

/-!
# Cancelling the projected change of starting point

The path in BGL, when projected back to BO, is a loop. Use an auxiliary
inverse which inserts the reverse loop before the given path. Its
composite with projection then inserts a path followed by its reverse.
-/
noncomputable section
namespace RegularityProfile.Ortho
open scoped Topology unitInterval
open HaefligerThurston.Geometric.OrthoReduction (clip clip_val clip_zero clip_one join join_start join_end join_zero join_fixed join_map join_cont)

variable [Regularity] {n : ℕ}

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
  (congrArg (reduction n) (route_seed n t)).trans (reduction_vertex n)

def retreat (q : I × OrthogonalFiber n) (t : I) := around q.2 (clip (q.1.val - t.val))

lemma retreat_start (q : I × OrthogonalFiber n) : retreat q 0 = around q.2 q.1 := by
  rw [retreat,show (0:I).val = 0 from rfl,sub_zero,clip_val]

lemma retreat_meet (q : I × OrthogonalFiber n) : retreat q q.1 = q.2.val.2 0 := by
  rw [retreat,sub_self,clip_zero,around_start,q.2.property.1]

def joinedPaths {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (s : X → I) (u v : X → I → Y) (hs : Continuous s)
    (hu : Continuous (fun z : X × I => u z.1 z.2))
    (hv : Continuous (fun z : X × I => v z.1 z.2))
    (h : ∀ z, u z (s z) = v z 0) : C(X,C(I,Y)) :=
  ContinuousMap.curry ⟨_, join_cont hs hu hv h⟩

lemma retreat_cont (n : ℕ) :
    Continuous (fun z : (I × OrthogonalFiber n) × I => retreat z.1 z.2) := by
  have cc : Continuous clip := continuous_projIcc (h:=zero_le_one)
  let s : (I × OrthogonalFiber n) × I → OrthogonalFiber n × I :=
    fun z => (z.1.2, clip (z.1.1.val - z.2.val))
  have hs : Continuous s := continuous_fst.snd.prodMk
    (cc.comp (continuous_fst.fst.subtype_val.sub continuous_snd.subtype_val))
  simpa only [Function.comp_def, s, retreat] using (around_cont n).comp hs

lemma original_cont (n : ℕ) :
    Continuous (fun z : (I × OrthogonalFiber n) × I => z.1.2.val.2 z.2) :=
  continuous_fst.snd.subtype_val.snd.eval continuous_snd

def detour (n : ℕ) : C(I × OrthogonalFiber n,C(I,BO n)) :=
  joinedPaths Prod.fst retreat (fun q => q.2.val.2)
    continuous_fst (retreat_cont n) (original_cont n) retreat_meet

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

end RegularityProfile.Ortho
