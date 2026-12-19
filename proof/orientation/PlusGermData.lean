import PlusGermActions

/-!
# The smooth framed space in the oriented convention

Both nerves are the degreewise clopen subspaces determined by positive
determinants of all arrows. They have their own fat realizations.
-/
noncomputable section
namespace HaefligerThurston.Geometric.Plus
open scoped Topology unitInterval
variable {n k : ℕ}

abbrev gammaPlus (n : ℕ) : Diagram := (germSystem n).oriented
abbrev barPlus (n : ℕ) : Diagram := (linearSystem n).oriented
abbrev BGammaPlus (n : ℕ) := (gammaPlus n).Space
abbrev BGLPlus (n : ℕ) := (barPlus n).Space

/-- In the germ nerve the sign is tested at the source of the given germ. -/
lemma germ_criterion (p : Strings (Model n) k) :
    (germSystem n).PositiveAt p ↔
    ∀ i j, 0 < (linearPart (p.val.2 i j)).det := Iff.rfl

lemma matrix_criterion (p : Lists (G n) k) :
    (linearSystem n).PositiveAt p ↔ ∀ i j, 0 < (p.val i j).val.det := Iff.rfl

lemma arrow_clopen (n : ℕ) : IsClopen {a : Arrow (Model n) | 0 < (linearPart a).det} :=
  (positive_clopen n).preimage continuous_derivative

def derivativeMap (n : ℕ) : Diagram.Transform (gammaPlus n) (barPlus n) where
  app k := ⟨fun a => ⟨normalSimplex (Model n) k a.val,a.property⟩,by
    apply Continuous.subtype_mk
    exact (normalSimplex (Model n) k).continuous.comp continuous_subtype_val⟩
  respects _ _ _ := rfl

def classifier (n : ℕ) : C(BGammaPlus n,BGLPlus n) := (derivativeMap n).realize

def forgetGerm (n : ℕ) : C(BGammaPlus n,BGamma n) := (germSystem n).forget.realize
def forgetLinear (n : ℕ) : C(BGLPlus n,BGL n) := (linearSystem n).forget.realize

lemma square (a : BGammaPlus n) :
    forgetLinear n (classifier n a) = normalBundle n (forgetGerm n a) := by
  induction a using Quot.ind with | mk _ => rfl

def pole (n : ℕ) : BGLPlus n :=
  (barPlus n).point ⟨neutral _ 0,fun _ _ => positive_one n⟩

def positiveOrigin (n : ℕ) : BGammaPlus n :=
  (gammaPlus n).point ⟨atVertex 0 0,by
    apply (germ_criterion _).mpr
    intro i j
    change 0 < (linearPart (unit (0:Model n))).det
    rw [linear_unit]
    exact positive_one n⟩

lemma classifier_origin (n : ℕ) : classifier n (positiveOrigin n) = pole n :=
  congrArg (barPlus n).point (Subtype.ext (normal_atVertex (0:Model n) 0))

abbrev Fiber (n : ℕ) := HomotopyFiber (classifier n) (pole n)

def point (n : ℕ) : Fiber n :=
  ⟨(positiveOrigin n,ContinuousMap.const _ (pole n)),(classifier_origin n).symm,rfl⟩

def forget (n : ℕ) : C(Fiber n,Framed n) where
  toFun z := ⟨(forgetGerm n z.val.1,(forgetLinear n).comp z.val.2),
    (congrArg (forgetLinear n) z.property.1).trans (square z.val.1),
    congrArg (forgetLinear n) z.property.2⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine ((forgetGerm n).continuous.comp continuous_subtype_val.fst).prodMk ?_
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (forgetLinear n).continuous.comp (continuous_fst.subtype_val.snd.eval continuous_snd)

lemma forget_point (n : ℕ) : forget n (point n) = basepoint n := rfl

end HaefligerThurston.Geometric.Plus
