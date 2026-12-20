import AffinePlotReduction
import PlaceComplexExact
import PlaceAWBinary
import PlacePhasePlot
import ThinPlotVertical

/-!
# Actual plot and array models for the integral assembly argument

The model action is restriction to finite ordered vertex tuples.
The reduction to the assembly complex has exactly the same positive
degree vanishing criterion as Mathlib's simplicial homology.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Model AffinePlot ThinArray CategoryTheory.Limits

variable {I S E D P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {a : Weight I} {n m : ℕ}

abbrev ordinary (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] : Model where
  obj n := Plot E n
  base _ := Plot.constant
  vertex _ := only_vertex _ _
  pull x u := x.pull (corner ∘ u)
  identity x := x.pull_identity
  base_pull _ := pull_constant _
  comp x f g := by
    rw [Plot.pull_comp]
    simp only [Function.comp_def,bary_corner]

abbrev family (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] : Model where
  obj n := Simplex a D P n
  base _ := Simplex.base
  vertex _ := Simplex.ext (fun _ => only_vertex _ _)
  pull x u := x.pull (corner ∘ u)
  identity x := x.pull_id
  base_pull _ := Simplex.ext (fun _ => pull_constant _)
  comp x f g := by
    erw [Simplex.pull_comp]
    simp only [Function.comp_def,bary_corner]

def evaluate (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (i : I) : Model.Map (family a D P) (ordinary (D × P)) where
  f x := x.val i
  based _ := rfl
  pull _ _ := rfl

def axis (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (i : I) : Model.Map (ordinary (D × P)) (family a D P) where
  f x := Simplex.single a i x
  based _ := by
    apply Simplex.ext
    intro j
    by_cases h : j = i
    · subst j;erw [Simplex.single_eq];rfl
    · erw [Simplex.single_ne _ h];rfl
  pull x v := (Simplex.single_pull _ _ _ _).symm

def mask (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (U : Set I) : Model.Map (family a D P) (family a D P) where
  f x := Simplex.mask U x
  based _ := by
    apply Simplex.ext
    intro i
    by_cases h : i ∈ U
    · erw [Simplex.mask_mem h]
    · erw [Simplex.mask_out h];rfl
  pull x v := (Simplex.mask_pull _ _ _).symm

theorem ordinary_iff (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) :
    IsZero ((AffinePlot.simplicial E).homology (ModuleCat.of ℤ ℤ) (n+1)) ↔
      Subsingleton ((ordinary E).complex.H (n+1)) := by
  rw [← exact_iff,Stairs.homology_iff_fill]
  rfl

theorem family_iff (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (n : ℕ) :
    IsZero ((ThinArray.simultaneous a D P).homology (ModuleCat.of ℤ ℤ) (n+1)) ↔
      Subsingleton ((family a D P).complex.H (n+1)) := by
  rw [← exact_iff,ThinArray.homology_iff_fill]
  rfl

lemma family_lower (h : ThinArray.Lower a D P n) :
    Assembly.Basis.AcyclicBelow (family a D P).complex n := by
  rintro (_|k) hk hn
  · exact False.elim (Nat.lt_irrefl _ hk)
  exact (family_iff a D P k).mp (h _ hk hn)

end HaefligerThurston.Placement.Linear
