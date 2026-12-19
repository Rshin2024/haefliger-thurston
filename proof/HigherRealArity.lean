import HigherRealJetComparison

/-! Partial relabelings of jet families, with unused variables sent to
zero. The resulting graded Lie maps commute with changes of support. -/

noncomputable section
namespace HaefligerThurston.Jets.Supports
open Module MvPolynomial WeightedCE WeightedCE.Grading Sharp

variable {A R J V : Type} [CommRing A] [Algebra ℚ A] [DecidableEq R] [Fintype R]
    (D : Supports R A) (f : J → Option V)

abbrev Poly (R J A : Type) [CommRing A] := MvPolynomial (Variables R J) A

def direction (R A : Type) [CommRing A] (f : J → Option V) (i : Variables R J) : Poly R V A :=
  match f i.1 with
  | none => 0
  | some a => X (a,i.2)

def subst (R A : Type) [CommRing A] (f : J → Option V) :
    Poly R J A →ₐ[A] Poly R V A :=
  aeval (direction R A f)

omit [DecidableEq R] [Fintype R] [Algebra ℚ A] in
lemma subst_C (a : A) : subst R A f (C a) = C a := aeval_C _ _

omit [DecidableEq R] [Fintype R] [Algebra ℚ A] in
lemma subst_X (i : Variables R J) :
    subst R A f (X i) = direction R A f i := aeval_X _ _

omit [Fintype R] in
lemma subst_deriv (a : R) (p : Poly R J A) :
    (D.jet V).d a (subst R A f p) = subst R A f ((D.jet J).d a p) := by
  change extend (D.B.d a) (shift a) _ = subst R A f (extend (D.B.d a) (shift a) p)
  induction p using MvPolynomial.induction_on with
  | C c => rw [subst_C,extend_C,extend_C,subst_C]
  | add p q h k => rw [map_add,map_add,h,k,map_add,map_add]
  | mul_X p i h =>
    have hx : extend (D.B.d a) (shift a) (subst R A f (X i)) =
        subst R A f (extend (D.B.d a) (shift a) (X i)) := by
      rw [extend_X,subst_X,subst_X]
      cases e : f i.1 <;> simp [direction,shift,e]
    simp only [map_mul,Derivation.leibniz,smul_eq_mul,h,hx,map_add]

omit [DecidableEq R] [Fintype R] [Algebra ℚ A] in
lemma subst_support (I : Ideal A) {p : Poly R J A} (hp : p ∈ lifted I (Variables R J)) :
    subst R A f p ∈ lifted I (Variables R V) := by
  induction hp using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨a,ha,rfl⟩ := h
    rw [subst_C]
    exact Ideal.mem_map_of_mem C ha
  | zero => rw [map_zero];exact Ideal.zero_mem _
  | add _ _ _ _ h k => rw [map_add];exact Ideal.add_mem _ h k
  | smul a _ _ h => rw [smul_eq_mul,map_mul];exact Ideal.mul_mem_left _ _ h

def fieldsAt (s : ℝ) : D.field J s →ₗ[ℚ] D.field V s :=
  (((subst R A f).toLinearMap.restrictScalars ℚ).compLeft R).domRestrict (D.field J s)
    |>.codRestrict (D.field V s) (fun x a => subst_support f _ (x.property a))

omit [Fintype R] in
lemma fieldsAt_apply (s : ℝ) (x : D.field J s) (a : R) :
    (D.fieldsAt f s x).val a = subst R A f (x.val a) := rfl

lemma fieldsAt_lie (s : ℝ) (x y : D.field J s) :
    D.fieldsAt f s (Laurent.internal (D.region J s) x y) =
    Laurent.internal (D.region V s) (D.fieldsAt f s x) (D.fieldsAt f s y) := by
  apply Subtype.ext
  funext a
  change subst R A f (vfBracket (D.jet J) x.val y.val a) =
    vfBracket (D.jet V) (D.fieldsAt f s x).val (D.fieldsAt f s y).val a
  simp only [vfBracket,HaefligerThurston.act,map_sub,map_sum,map_mul,fieldsAt_apply,
    subst_deriv]

def seriesAt (s : ℝ) : Laurent (D.region J s) →ₗ[ℚ] Laurent (D.region V s) :=
  Finsupp.mapRange.linearMap (D.fieldsAt f s)

lemma seriesAt_pure (s : ℝ) (i : ℤ) (x : D.field J s) :
    D.seriesAt f s (Laurent.pure _ i x) = Laurent.pure _ i (D.fieldsAt f s x) := by
  change Finsupp.mapRange.linearMap (D.fieldsAt f s) (Finsupp.single i x) = _
  rw [Finsupp.mapRange.linearMap_apply,Finsupp.mapRange_single];rfl

lemma seriesAt_lie (s : ℝ) (x y : Laurent (D.region J s)) :
    D.seriesAt f s ⁅x,y⁆ = ⁅D.seriesAt f s x,D.seriesAt f s y⁆ := by
  induction x using Laurent.induction (D.region J s) with
  | zero => simp
  | add _ _ h k => rw [add_lie,map_add,h,k,map_add,add_lie]
  | one i x =>
    induction y using Laurent.induction (D.region J s) with
    | zero => simp
    | add _ _ h k => rw [lie_add,map_add,h,k,map_add,lie_add]
    | one j y =>
      rw [Laurent.lie_pure,seriesAt_pure,seriesAt_pure,seriesAt_pure,Laurent.lie_pure,fieldsAt_lie]

def change (s : ℝ) : GradedMap (Laurent.grading (D.region J s)) (Laurent.grading (D.region V s)) where
  f := D.seriesAt f s
  degrees n := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(D.seriesAt_pure f s n x).symm⟩
  lie x _ y _ := by rw [err,seriesAt_lie,sub_self]

variable {s t : ℝ}

lemma change_inc (hs : 0 ≤ s) (h : s<t) (x : Laurent (D.region J s)) :
    (D.change f t).f ((D.inclusion J hs h).f x) =
      (D.inclusion V hs h).f ((D.change f s).f x) := by
  induction x using Laurent.induction (D.region J s) with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | one n x =>
    change D.seriesAt f t (Laurent.includeSeries _ _ _ (Laurent.pure _ n x)) =
      Laurent.includeSeries _ _ _ (D.seriesAt f s (Laurent.pure _ n x))
    rw [Laurent.inc_pure,seriesAt_pure,seriesAt_pure,Laurent.inc_pure];rfl

lemma change_chain (hs : 0 ≤ s) (h : s<t) (x : E (Laurent (D.region J s))) :
    (D.change f t).chain ((D.inclusion J hs h).chain x) =
      (D.inclusion V hs h).chain ((D.change f s).chain x) := by
  simp only [GradedMap.chain,AlgHom.toLinearMap_apply]
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp only [AlgHom.commutes]
  | add _ _ h k => simp only [map_add,h,k]
  | ι_mul u y ih => simp only [map_mul,ExteriorAlgebra.map_apply_ι,change_inc,ih]

end HaefligerThurston.Jets.Supports
