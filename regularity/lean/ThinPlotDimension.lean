import ThinPlotIso
import AffinePlotHomology

/-!
# The degree-two comparison for all splittings of Euclidean space

The one- and two-dimensional homology inputs in the vertical comparison
are now available on finite-dimensional real normed spaces with the
same hypotheses on dimension as the ordinary Euclidean result.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Rapid ThinArray AffinePlot Set Filter CategoryTheory.Limits

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

def changed (e : E ≃L[ℝ] F) (x : Plot E n) : Plot F n where
  val t := linearChange e (x.val t)
  smooth := Placement.admissible_linear x.smooth e
  based := by rw [x.based,map_one]

def linearMap (e : E ≃L[ℝ] F) : Model.Map (ordinary E) (ordinary F) where
  f := changed e
  based _ := by
    apply Plot.ext
    intro t
    change linearChange e (Plot.constant.val t) = Plot.constant.val t
    rw [constant_value,map_one,constant_value]
  pull x v := by
    apply Plot.ext
    intro t
    change linearChange e ((Plot.pull x (corner ∘ v)).val t) =
      ((changed e x).pull (corner ∘ v)).val t
    rw [Plot.pull_apply,Plot.pull_apply,map_mul,map_inv]
    rfl

lemma linear_restore (e : E ≃L[ℝ] F) (z : (ordinary E).A) :
    (linearMap e.symm).linear ((linearMap e).linear z) = z := by
  apply Model.on_gen (f:=(linearMap e.symm).linear.comp (linearMap e).linear) (g:=AddMonoidHom.id _)
  intro n x
  rw [AddMonoidHom.comp_apply,Model.Map.linear_gen,Model.Map.linear_gen]
  exact congrArg (Model.gen (M:=ordinary E)) (Plot.ext (fun t => linear_cancel e (x.val t)))

theorem linear_homology (e : E ≃L[ℝ] F)
    (h : IsZero ((simplicial F).homology (ModuleCat.of ℤ ℤ) (n+1))) :
    IsZero ((simplicial E).homology (ModuleCat.of ℤ ℤ) (n+1)) := by
  apply (ordinary_iff E _).mpr
  apply ((ordinary E).complex.vanishes _).mpr
  intro z hz
  have he := (linearMap e).chain.onCycles _ hz
  have hv := ((ordinary F).complex.vanishes _).mp ((ordinary_iff F n).mp h) he
  have hw := (linearMap e.symm).chain.onBounds _ hv
  change (linearMap e.symm).linear ((linearMap e).linear z) ∈ _ at hw
  rwa [linear_restore] at hw

theorem ordinary_two (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (h : 2 ≤ Module.finrank ℝ E) :
    IsZero ((simplicial E).homology (ModuleCat.of ℤ ℤ) 2) := by
  let k := Module.finrank ℝ E - 2
  let e : E ≃L[ℝ] DimSpace k := ContinuousLinearEquiv.ofFinrankEq (by
    rw [finrank_euclideanSpace,Fintype.card_fin]
    unfold k
    omega)
  exact linear_homology e (AffinePlot.homology_two k)

end HaefligerThurston.Placement.Linear

namespace HaefligerThurston.ThinArray
open Placement.Linear CategoryTheory.Limits Tail

variable {I : Type}

theorem below_two (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] : Lower a D P 2 := by
  intro k hk he
  rw [show k=1 by omega]
  exact homology_one _ _ _

def comparisonTwo (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (h : 2 ≤ Module.finrank ℝ (D × P)) :
    (family a D P).complex.H 2 ≃+ Bar.Homology (Bar.reduced (tails a D P)) 2 :=
  comparisonIso (below_two _ _ _) (ordinary_two _ h)

theorem homology_two_iff_tail (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (h : 2 ≤ Module.finrank ℝ (D × P)) :
    IsZero ((simultaneous a D P).homology (ModuleCat.of ℤ ℤ) 2) ↔
      Subsingleton (Bar.Homology (Bar.reduced (tails a D P)) 2) :=
  homology_iff_tail (below_two _ _ _) (ordinary_two _ h)

end HaefligerThurston.ThinArray
