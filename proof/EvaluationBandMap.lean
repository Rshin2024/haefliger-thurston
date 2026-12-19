import EvaluationBand
/-!
# Lie maps of actual bands from time-dependent differential substitutions

The bracket is computed before masking in the source and target.
Substitution preserves every T-adic congruence, including those caused
by masking, because the substitution fixes T.
-/
noncomputable section
namespace HaefligerThurston.Evaluation.Poly
open Sharp WeightedCE WeightedCE.Grading Polynomial Jets

variable {ι A B : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [CommRing B]
  [Algebra ℚ A] [Algebra ℚ B] {D : Chart ι A} {E : Chart ι B}
  {I : Ideal A} {K : Ideal B} {a N : ℕ}

lemma polynomial_mem (s : Region D (fields ι I)) (v : Band s a N) (i : ι) :
    polynomial s a N v i ∈ Ideal.map C I := by
  apply Ideal.mem_map_C_iff.mpr
  intro k
  rw [polynomial, LinearMap.comp_apply, pack_coeff s (Int.natCast_nonneg a) (Slice.lower_incl v)]
  exact (index s k (Slice.incl v)).property i

structure Sub (D : Chart ι A) (E : Chart ι B) (I : Ideal A) (K : Ideal B) where
  φ : DiffMap D (poly E)
  support : ∀ a ∈ I, φ.hom a ∈ Ideal.map C K

namespace Sub
variable (F : Sub D E I K) (s : Region D (fields ι I)) (t : Region E (fields ι K))

def ext := extend F.φ (flat E)

omit [Fintype ι] in
@[simp] lemma ext_X : F.ext.hom X = X := extend_X _ _
omit [Fintype ι] in
@[simp] lemma ext_C (a : A) : F.ext.hom (C a) = F.φ.hom a := extend_C _ _ _

lemma exists_band (v : Band s a N) :
    ∃ w : Band t a N, Close (X : B[X]) N (polynomial t a N w)
      (F.ext.hom ∘ polynomial s a N v) := by
  apply realize
  · intro k i
    exact Ideal.mem_map_C_iff.mp
      (supp F.φ (flat E) F.support (polynomial_mem s v i)) k
  · intro i
    have h := map_dvd F.ext.hom (polynomial_low s v i)
    rw [map_pow,ext_X] at h
    exact h

def image (v : Band s a N) : Band t a N := (F.exists_band s t v).choose

lemma spec (v : Band s a N) : Close (X : B[X]) N (polynomial t a N (F.image s t v))
    (F.ext.hom ∘ polynomial s a N v) := (F.exists_band s t v).choose_spec

lemma add (v w : Band s a N) : F.image s t (v+w) = F.image s t v + F.image s t w := by
  apply polynomial_injective
  intro i
  apply (F.spec s t (v+w) i).trans
  rw [map_add, map_add, Function.comp_apply, Pi.add_apply, Pi.add_apply, map_add]
  exact ((F.spec s t v i).add (F.spec s t w i)).symm

lemma smul (c : ℚ) (v : Band s a N) : F.image s t (c • v) = c • F.image s t v := by
  apply polynomial_injective
  intro i
  apply (F.spec s t (c • v) i).trans
  rw [map_smul, map_smul, Function.comp_apply, Pi.smul_apply, Pi.smul_apply, map_rat_smul]
  exact ((F.spec s t v i).smul c).symm

lemma lie (v w : Band s a N) : F.image s t ⁅v,w⁆ = ⁅F.image s t v, F.image s t w⁆ := by
  apply polynomial_injective
  intro i
  apply (F.spec s t _ i).trans
  have e := (polynomial_bracket s v w i).map F.ext.hom
  rw [ext_X] at e
  apply e.trans
  have q := Close.bracket (flat E) (F.spec s t v) (F.spec s t w) i
  rw [← F.ext.bracket] at q
  exact (q.symm).trans (polynomial_bracket t _ _ i).symm

def lift (a N : ℕ) : Band s a N →ₗ⁅ℚ⁆ Band t a N where
  toFun := F.image s t
  map_add' := F.add s t
  map_smul' := F.smul s t
  map_lie' := fun {x y} => F.lie s t x y

lemma lift_spec (v : Band s a N) : Close (X : B[X]) N (polynomial t a N (F.lift s t a N v))
    (F.ext.hom ∘ polynomial s a N v) := F.spec s t v

end Sub
end HaefligerThurston.Evaluation.Poly
