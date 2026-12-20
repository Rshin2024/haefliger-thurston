import FiniteDirect.PlainCompareGerms
import FiniteDirect.GermNerve

/-!
# Degreewise homeomorphisms of the two nerves

In the matrix presentation the inverse of the arrow i → j occurs
in the opposite position. Consequently the ordinary topology on units,
which sees both the value and its inverse, is recovered coordinatewise.
-/
noncomputable section
namespace PlainFiniteHaefliger
open FiniteOrderTools
variable {n k : ℕ}

section Germs
variable [FiniteDirect.Regularity]

def germLevel (n k : ℕ) : GermNerve n k ≃ₜ FiniteGerms.Strings (E n) k := by
  let h : (V k → V k → Arrow n) ≃ₜ (V k → V k → FiniteGerms.Arrow (E n)) :=
    Homeomorph.piCongrRight (fun _ => Homeomorph.piCongrRight (fun _ => arrowHomeo n))
  refine ((Homeomorph.refl (V k → E n)).prodCongr h).subtype ?_
  rintro ⟨v,g⟩
  constructor
  · rintro ⟨ends,diag,prod⟩
    refine ⟨fun i j => (forward_source _).trans (ends i j).1,
      fun i j => (forward_target _).trans (ends i j).2,?_,
      fun i j l => (composite_iff _ _ _).mp (prod i j l)⟩
    exact fun i => congrArg forward (diag i)
  intro law
  refine ⟨fun i j => ⟨(forward_source _).symm.trans (law.source i j),
    (forward_target _).symm.trans (law.target i j)⟩,
    fun i => (arrowHomeo n).injective (law.identity i),
    fun i j l => (composite_iff _ _ _).mpr (law.product i j l)⟩

lemma germ_level_apply (p : GermNerve n k) (i j : V k) :
    (germLevel n k p).val.2 i j = forward (p.val.2 i j) := rfl

lemma germ_level_face (i : V (k+1)) (p : GermNerve n (k+1)) :
    germLevel n k (germFace n k i p) =
      FiniteGerms.restrictΓ (E n) i.succAbove (germLevel n (k+1) p) := rfl

end Germs

def asUnit (p : LinearNerve n k) (i j : V k) : FiniteGerms.GL (E n) :=
  ⟨p.val i j,p.val j i,(p.property.2 j i j).symm.trans (p.property.1 j),
    (p.property.2 i j i).symm.trans (p.property.1 i)⟩

def linearLevel (n k : ℕ) :
    LinearNerve n k ≃ₜ FiniteGerms.Lists (FiniteGerms.GL (E n)) k where
  toFun p := ⟨asUnit p,fun i => Units.ext (p.property.1 i),
    fun i j l => Units.ext (p.property.2 i j l)⟩
  invFun p := ⟨fun i j => (p.val i j).val,fun i => congrArg Units.val (p.property.identity i),
    fun i j l => congrArg Units.val (p.property.product i j l)⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (funext fun _ => funext fun _ => Units.ext rfl)
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine continuous_pi fun i => continuous_pi fun j => Units.continuous_iff.mpr ⟨?_,?_⟩
    · exact (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
    · exact (continuous_apply i).comp ((continuous_apply j).comp continuous_subtype_val)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => continuous_pi fun j =>
      Units.continuous_val.comp
        ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))

lemma linear_level_face (i : V (k+1)) (p : LinearNerve n (k+1)) :
    linearLevel n k (linearFace n k i p) =
      FiniteGerms.restrictG (FiniteGerms.GL (E n)) i.succAbove (linearLevel n (k+1) p) := rfl

lemma level_square [FiniteDirect.Regularity] (p : GermNerve n k) :
    linearLevel n k (differentiate p) = FiniteGerms.normalSimplex (E n) k (germLevel n k p) :=
  Subtype.ext (funext fun i => funext fun j => Units.ext (forward_derivative (p.val.2 i j)).symm)

end PlainFiniteHaefliger
