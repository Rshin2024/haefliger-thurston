import SharpLaurent

/-! The comparison is coefficientwise inclusion. The test current on
arbitrary fields uses a cutoff strictly inside the larger support. -/
namespace HaefligerThurston.Sharp.Laurent
noncomputable section
open Finsupp HaefligerThurston.WeightedCE HaefligerThurston.WeightedCE.Grading

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℚ A]
  {C : Chart ι A} {S T : Submodule ℚ (ι → A)}
  (s : Region C S) (t : Region C T) (h : T ≤ S)

def includeSeries (h : T ≤ S) : Laurent t →ₗ[ℚ] Laurent s :=
  Finsupp.mapRange.linearMap (Submodule.inclusion h)

lemma inc_pure (i : ℤ) (x : T) : includeSeries s t h (pure t i x) =
    pure s i (Submodule.inclusion h x) := by
  change (Finsupp.mapRange.linearMap (Submodule.inclusion h)) (single i x) =
    single i (Submodule.inclusion h x)
  rw [mapRange.linearMap_apply,mapRange_single]

lemma inc_bracket (x y : Laurent t) :
    includeSeries s t h ⁅x,y⁆ = ⁅includeSeries s t h x,includeSeries s t h y⁆ := by
  induction x using induction t with
  | zero => simp
  | add _ _ j k => rw [add_lie,map_add,j,k,map_add,add_lie]
  | one i x =>
    induction y using induction t with
    | zero => simp
    | add _ _ j k => rw [lie_add,map_add,j,k,map_add,lie_add]
    | one j y => rw [lie_pure,inc_pure,inc_pure,inc_pure,lie_pure]; rfl

def compare (h : T ≤ S) : GradedMap (grading t) (grading s) where
  f := includeSeries s t h
  degrees := by
    rintro i _ ⟨x,rfl⟩
    exact ⟨Submodule.inclusion h x, (inc_pure s t h i x).symm⟩
  lie := by
    intro x _ y _
    rw [err,inc_bracket,sub_self]

def toOuter (c : Collar C T S) : (ι → A) →ₗ[ℚ] S :=
  LinearMap.codRestrict S c.cut c.support

def current (c : Collar C T S) : Current (grading c.outer) (vfBracket C) T where
  T n := pure c.outer n ∘ₗ toOuter c
  homogeneous n x := ⟨toOuter c x,rfl⟩
  mixed := by
    intro i j x y hy
    rw [LinearMap.comp_apply,LinearMap.comp_apply,lie_pure,LinearMap.comp_apply,Nat.cast_add]
    apply congrArg (pure c.outer _)
    exact Subtype.ext (c.removed_inner x y hy)

lemma current_faithful (c : Collar C T S) (i : ℕ) (x : ι → A)
    (hx : x ∈ T) (h : (current c).T i x = 0) : x = 0 := by
  have e : toOuter c x = 0 := (pure_eq_zero c.outer i _).mp h
  exact (c.id _ hx).symm.trans (congrArg Subtype.val e)

variable {U V B : Submodule ℚ (ι → A)}
    (tc : Collar C T V) (vc : Collar C V U) (uc : Collar C U S) (sc : Collar C S B)

def comparison : GradedMap (grading tc.inner) (grading sc.outer) :=
  compare sc.outer tc.inner (tc.sub.trans (vc.sub.trans (uc.sub.trans sc.sub)))

def realizes (a : ℕ) :
    Inclusion (comparison tc vc uc sc) (current sc) T V U a where
  sm := tc
  mid := vc
  big := uc
  covers := by
    rintro ⟨k,x,⟨X,rfl⟩⟩ hk
    change (a:ℤ) ≤ k at hk
    refine ⟨X,X.property,?_⟩
    change includeSeries _ _ _ (pure _ k X) = pure _ (k.toNat:ℤ) (toOuter sc X)
    rw [inc_pure,Int.toNat_of_nonneg (by omega)]
    apply congrArg (pure _ _)
    exact Subtype.ext (sc.id _ (uc.sub (vc.sub (tc.sub X.property)))).symm
  faithful := fun i x hx h => current_faithful sc i x (uc.sub (vc.sub (tc.sub hx))) h

end
end HaefligerThurston.Sharp.Laurent
