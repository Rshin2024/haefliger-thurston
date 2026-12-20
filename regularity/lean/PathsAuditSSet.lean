import PathsAuditQuotient

/-! All simplicial operators on the literal right-action quotient.
The resulting simplicial set is isomorphic to the based plot model. -/

noncomputable section
namespace HaefligerThurston.Paths.Audit
open Rapid AffinePlot Set Filter Topology
open scoped Classical ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n m : ℕ} {f : Point n → Diff E} {r : ℝ}
open CategoryTheory Simplicial
variable [FiniteDimensional ℝ E]

lemma injective : Function.Injective (normalize (E:=E) (n:=n)) :=
  (bijection E n).injective

def orbitSpace (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : SSet.{0} where
  obj s := Classes E s.unop.len
  map f := ↾fun x => pull (fun i => corner (f.unop.toOrderHom i)) x
  map_id s := by
    apply ConcreteCategory.hom_ext
    intro x
    change pull corner x=x
    apply injective
    rw [normalize_pull,Plot.pull_identity]
  map_comp {s t u} f g := by
    apply ConcreteCategory.hom_ext
    intro x
    change pull _ x = pull _ (pull _ x)
    apply injective
    rw [normalize_pull,normalize_pull,normalize_pull,Plot.pull_comp]
    simp only [bary_corner]
    rfl

def normalizedIso (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : orbitSpace E ≅ AffinePlot.simplicial E :=
  NatIso.ofComponents (fun x => (bijection E x.unop.len).toIso) (by
    intro s t f
    apply ConcreteCategory.hom_ext
    intro x
    exact normalize_pull (fun i => corner (f.unop.toOrderHom i)) x)

end HaefligerThurston.Paths.Audit
