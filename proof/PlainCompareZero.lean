import PlainCompareRealize

/-!
# Codimension zero

Both nerves have one simplex in each degree. As we use fat realization,
we compare the two realizations by a homeomorphism and contract the
path fiber by keeping shorter and shorter tails of a path.
-/
noncomputable section
namespace PlainHaefliger.Zero
open scoped Topology unitInterval

private theorem only_germ : Subsingleton (Arrow 0) := by
  refine ⟨fun a b => ?_⟩
  induction a using Quot.ind with
  | mk u =>
    induction b using Quot.ind with
    | mk v =>
      exact Quot.sound (show same u v from
        ⟨Subsingleton.elim _ _,Filter.Eventually.of_forall fun _ => Subsingleton.elim _ _⟩)

private theorem only_string (k : ℕ) : Subsingleton (GermNerve 0 k) := by
  let _ := only_germ
  infer_instance

private theorem only_matrices (k : ℕ) : Subsingleton (LinearNerve 0 k) := by
  let _ : Subsingleton (Matrix 0) := ⟨fun _ _ => ContinuousLinearMap.ext fun _ =>
    Subsingleton.elim _ _⟩
  infer_instance

private def string (k : ℕ) : GermNerve 0 k :=
  ⟨(fun _ => 0,fun _ _ => identity 0),fun _ _ => ⟨rfl,rfl⟩,fun _ => rfl,
    fun _ _ _ => (origin 0).property.2.2 0 0 0⟩

private def erase (z : Pieces (LinearNerve 0)) : BGamma 0 :=
  Quot.mk _ ⟨z.1,z.2.1,string z.1⟩

private theorem erase_face (a b : Pieces (LinearNerve 0)) (h : Face (linearFace 0) a b) :
    erase a = erase b := by
  cases h with
  | glue i t p => exact Quot.sound (.glue i t (string _))

def normalHomeo : BGamma 0 ≃ₜ BGL 0 where
  toFun := normal 0
  invFun := Quot.lift erase erase_face
  left_inv x := by
    induction x using Quot.ind with
    | mk a =>
      exact congrArg (fun p => Quot.mk (Face (germFace 0)) ⟨a.1,a.2.1,p⟩)
        ((only_string a.1).elim _ _)
  right_inv x := by
    induction x using Quot.ind with
    | mk a =>
      exact congrArg (fun p => Quot.mk (Face (linearFace 0)) ⟨a.1,a.2.1,p⟩)
        ((only_matrices a.1).elim _ _)
  continuous_toFun := normal_continuous 0
  continuous_invFun := continuous_quot_lift erase_face (by
    apply continuous_sigma_iff.mpr
    intro k
    exact (continuous_quot_mk (r:=Face (germFace 0))).comp
      ((continuous_sigmaMk («σ»:=fun j => Δ j × GermNerve 0 j) (i:=k)).comp
        (continuous_fst.prodMk (continuous_const (y:=string k)))))

lemma path (z : Framed 0) : Joined z (basepoint 0) := by
  let u : C(I × I,BGL 0) := ⟨fun t => z.val.2 (Set.Icc.convexComb t.1 1 t.2),
    z.val.2.continuous.comp (Set.Icc.continuous_convexComb_prod.comp
      (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))⟩
  let H : C(I,Framed 0) :=
    ⟨fun t => ⟨(normalHomeo.symm (z.val.2 t),u.curry t),by
      change z.val.2 (Set.Icc.convexComb t 1 0) =
        normalHomeo (normalHomeo.symm (z.val.2 t)) ∧
        z.val.2 (Set.Icc.convexComb t 1 1) = vertex 0
      rw [Set.Icc.convexComb_zero,Set.Icc.convexComb_one,normalHomeo.apply_symm_apply]
      exact ⟨rfl,z.property.2⟩⟩,
      by
        apply Continuous.subtype_mk
        exact (normalHomeo.symm.continuous.comp z.val.2.continuous).prodMk
          u.curry.continuous⟩
  refine ⟨⟨H,Subtype.ext (Prod.ext ?_ (ContinuousMap.ext ?_)),
    Subtype.ext (Prod.ext ?_ (ContinuousMap.ext ?_))⟩⟩
  · exact (congrArg normalHomeo.symm z.property.1).trans
      (normalHomeo.symm_apply_apply z.val.1)
  · exact fun t => congrArg z.val.2 (Set.Icc.convexComb_zero_one t)
  · have e : z.val.2 1 = normalHomeo (basepoint 0).val.1 :=
      z.property.2.trans (basepoint 0).property.1
    exact (congrArg normalHomeo.symm e).trans (normalHomeo.symm_apply_apply _)
  · exact fun t => (congrArg z.val.2 (Set.Icc.convexComb_eq (1 : I) t)).trans z.property.2

theorem components : Subsingleton (HomotopyGroup.Pi 0 (Framed 0) (basepoint 0)) := by
  let _ : PathConnectedSpace (Framed 0) :=
    ⟨⟨basepoint 0⟩,fun x y => (path x).trans (path y).symm⟩
  exact HomotopyGroup.pi0EquivZerothHomotopy.injective.subsingleton

end PlainHaefliger.Zero
