import Uniform.ForgetSpace

/-!
# A point distinguished by the retained barycentric weights

The interior of the identity edge and its endpoint are distinct in
the fat realization. Moving the weights from the midpoint to one end
supplies the required path in the linear realization.
-/
noncomputable section
namespace RegularityProfile.Forget
open scoped Topology ContDiff unitInterval

variable {R S : Regularity} {n k : ℕ}

private lemma inserted_zero (i : V (k+1)) (t : Δ k) :
    (stdSimplex.map i.succAbove t).val i = 0 := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove t.val i = 0
  simp [FunOnFinite.linearMap_apply_apply]

private lemma inserted_old (i : V (k+1)) (t : Δ k) (j : V k) :
    (stdSimplex.map i.succAbove t).val (i.succAbove j) = t.val j := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove t.val (i.succAbove j) = _
  simp [FunOnFinite.linearMap_apply_apply,Finset.sum_filter]

private def concentrated (S : Regularity) (n : ℕ) : @BGamma S n → Prop :=
  Quot.lift (fun p : Pieces (@GermNerve S n) => ∃ i, p.2.1.val i = 1) (by
    rintro _ _ h
    cases h with
    | glue i t a =>
      apply propext
      constructor
      · rintro ⟨j,hj⟩
        cases j using Fin.succAboveCases i with
        | x => exact (zero_ne_one ((inserted_zero i t).symm.trans hj)).elim
        | p j => exact ⟨j,(inserted_old i t j).symm.trans hj⟩
      · rintro ⟨j,hj⟩
        exact ⟨i.succAbove j,(inserted_old i t j).trans hj⟩)

private def segment : C(I,Δ 1) where
  toFun t := ⟨![(1-t.val)/2,(1+t.val)/2],
    Fin.forall_fin_two.mpr ⟨div_nonneg (sub_nonneg.mpr t.property.2) (by norm_num),
      div_nonneg (add_nonneg zero_le_one t.property.1) (by norm_num)⟩,
    by rw [Fin.sum_univ_two]; simp; ring⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    refine Fin.forall_fin_two.mpr ⟨?_,?_⟩
    · exact (continuous_const.sub continuous_subtype_val).div_const _
    · exact (continuous_const.add continuous_subtype_val).div_const _

private lemma segment_one :
    segment 1 = stdSimplex.map (0 : V 1).succAbove (stdSimplex.vertex 0) := by
  apply Subtype.ext
  funext i
  cases i using Fin.succAboveCases (0 : V 1) with
  | x => rw [inserted_zero]; norm_num [segment]
  | p i =>
    have e : i = 0 := Subsingleton.elim _ _
    subst i
    rw [inserted_old]
    change (1+(1:ℝ))/2 = (Pi.single 0 1 : V 0 → ℝ) 0
    norm_num

private def edge (S : Regularity) (n : ℕ) : @GermNerve S n 1 :=
  ⟨(fun _ => 0,fun _ _ => @identity S n 0),
    fun _ _ => ⟨rfl,rfl⟩,fun _ => rfl,fun _ _ _ => (@origin S n).property.2.2 0 0 0⟩

private def path (S : Regularity) (n : ℕ) : C(I,BGL n) where
  toFun t := Quot.mk (Face (linearFace n)) ⟨1,segment t,@differentiate S n 1 (edge S n)⟩
  continuous_toFun :=
    (continuous_quot_mk (r:=Face (linearFace n))).comp
      ((continuous_sigmaMk («σ»:=fun j => Δ j × LinearNerve n j) (i:=1)).comp
        (segment.continuous.prodMk continuous_const))

private lemma path_end (S : Regularity) (n : ℕ) : path S n 1 = vertex n := by
  let p := @differentiate S n 1 (edge S n)
  change Quot.mk (Face (linearFace n)) ⟨1,segment 1,p⟩ = _
  rw [segment_one]
  apply (Quot.sound (Face.glue (d:=linearFace n) (0:V 1) (stdSimplex.vertex 0) p)).trans
  refine congrArg (fun a : LinearNerve n 0 =>
    Quot.mk (Face (linearFace n)) ⟨0,stdSimplex.vertex 0,a⟩) ?_
  exact Subtype.ext (funext fun _ => funext fun _ => fderiv_id)

def midpoint (S : Regularity) (n : ℕ) : @Framed S n :=
  ⟨(cell (segment 0) (edge S n),path S n),rfl,path_end S n⟩

theorem midpoint_ne (h : R.val ≤ S.val) (n : ℕ) :
    framed h n (midpoint S n) ≠ @basepoint R n := by
  intro he
  have hv : concentrated R n (framed h n (midpoint S n)).val.1 := by
    rw [he]
    refine ⟨0,?_⟩
    change (Pi.single 0 1 : V 0 → ℝ) 0 = 1
    simp
  change ∃ i, (segment 0).val i = 1 at hv
  obtain ⟨i,hi⟩ := hv
  have half : ∀ j, (segment 0).val j = 1/2 := by
    exact Fin.forall_fin_two.mpr ⟨by norm_num [segment],by norm_num [segment]⟩
  exact (by norm_num : (1:ℝ)/2 ≠ 1) ((half i).symm.trans hi)

end RegularityProfile.Forget
