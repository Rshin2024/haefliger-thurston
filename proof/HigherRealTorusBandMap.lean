import HigherRealTorusSubst

/-! Substitution and projection on periodic polynomial bands. -/

noncomputable section
namespace HaefligerThurston.TorusJets
open Prefix.Phase Evaluation Polynomial WeightedCE.Grading
attribute [local instance] coeffRing

variable {ι J K : Type} [Fintype ι] [DecidableEq ι] {b : Frame ι} {a d N U : ℕ}

abbrev pack (b : Frame ι) (J : Type) (a N : ℕ) := Encode.polynomial (closed b J) a N

lemma pack_per (x : Band b J a N) (i : ι) : Per b (pack b J a N x i) := by
  apply (per_iff _).mpr
  intro k
  rw [pack,Encode.polynomial,LinearMap.comp_apply,
    Encode.pack_coeff _ (Int.natCast_nonneg a) (Slice.lower_incl _)]
  exact (Encode.index _ _ (Slice.incl x)).property i

lemma pack_project (h : d ≤ a) (e : U ≤ N) (x : Band b J a N) :
    Close (X : Coeff ι J) U (pack b J d U (project b J h e x)) (pack b J a N x) := by
  change Close _ U (Encode.pack (closed b J) ((weight b J).mask U (Slice.incl x)))
    (Encode.pack (closed b J) (Slice.incl x))
  exact Encode.masked _ (Slice.lower_incl x) _

namespace Subst
variable {v : J → Coeff ι K} (hv : ∀ j, Per b (v j))

include hv in
lemma exists_image (x : Band b J a N) :
    ∃ y : Band b K a N, Close (X : Coeff ι K) N (pack b K a N y)
      ((subst v).hom ∘ pack b J a N x) := by
  apply Encode.realize
  · intro k i
    exact (per_iff _).mp ((pack_per x i).subst hv) k
  · intro i
    have he := map_dvd (subst v).hom (Encode.polynomial_low (closed b J) x i)
    rw [map_pow,subst_X] at he
    exact he

def image (hv : ∀ j, Per b (v j)) (x : Band b J a N) :=
  (exists_image hv x).choose

lemma spec (x : Band b J a N) :
    Close (X : Coeff ι K) N (pack b K a N (image hv x))
      ((subst v).hom ∘ pack b J a N x) := (exists_image hv x).choose_spec

lemma add (x y : Band b J a N) : image hv (x+y) = image hv x + image hv y := by
  apply Encode.polynomial_injective
  intro i
  apply (spec hv (x+y) i).trans
  change Cong X N ((subst v).hom (pack b J a N (x+y) i))
    (pack b K a N (image hv x+image hv y) i)
  rw [map_add,map_add,Pi.add_apply,Pi.add_apply,map_add]
  exact ((spec hv x i).add (spec hv y i)).symm

lemma smul (q : ℚ) (x : Band b J a N) : image hv (q • x) = q • image hv x := by
  apply Encode.polynomial_injective
  intro i
  apply (spec hv (q • x) i).trans
  change Cong X N ((subst v).hom (pack b J a N (q • x) i))
    (pack b K a N (q • image hv x) i)
  rw [map_smul,map_smul,Pi.smul_apply,Pi.smul_apply,map_rat_smul]
  exact ((spec hv x i).smul q).symm

lemma lie (x y : Band b J a N) :
    image hv ⁅x,y⁆ = ⁅image hv x,image hv y⁆ := by
  apply Encode.polynomial_injective
  intro i
  apply (spec hv _ i).trans
  have e := (Encode.polynomial_bracket (closed b J) x y i).map (subst v).hom
  rw [subst_X] at e
  apply e.trans
  have q := Close.bracket (Poly.flat (D ι K)) (spec hv x) (spec hv y) i
  rw [← (subst v).bracket] at q
  exact q.symm.trans (Encode.polynomial_bracket (closed b K) _ _ i).symm

def lift (hv : ∀ j, Per b (v j)) (a N : ℕ) : Band b J a N →ₗ⁅ℚ⁆ Band b K a N where
  toFun := image hv
  map_add' := add hv
  map_smul' := smul hv
  map_lie' := fun {_ _} => lie hv _ _

lemma lift_spec (x : Band b J a N) :
    Close (X : Coeff ι K) N (pack b K a N (lift hv a N x))
      ((subst v).hom ∘ pack b J a N x) := spec hv _

end Subst
end HaefligerThurston.TorusJets
