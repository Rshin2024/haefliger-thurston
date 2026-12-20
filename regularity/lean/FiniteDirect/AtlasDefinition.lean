import FiniteDirect.Order
import FiniteDirect.PlaqueField
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The simplicial set of transverse atlases

A field specifies a chart germ above each point of the product of a
closed simplex with Euclidean space. Its local transverse and inverse
coordinates have extensions of class Cʳ in the ambient variables for
the fixed positive order r. Two fields give the same atlas when they
describe the same plaque germs everywhere.

We construct the simplex operators directly on fields. In particular
the chart at a point of a pulled-back field uses only the given chart
at its image, including for degeneracies and at simplex corners.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteAtlasTools

open FiniteTransport FiniteTransport.Plaque Filter CategoryTheory Simplicial
open scoped ContDiff Topology

variable {n j m k : ℕ}

abbrev Charts (n k : ℕ) := Plaque.Field n k

/-- Equality of the germs at each prescribed center. -/
def Equivalent (d e : Charts n k) : Prop :=
  ∀ a x, Here (d.maps a x) (e.maps a x) a x

def relation (n k : ℕ) : Setoid (Charts n k) where
  r := Equivalent
  iseqv := by
    constructor
    · exact fun _ _ _ => Eventually.of_forall fun _ => rfl
    · exact fun h a x => (h a x).mono fun _ e => e.symm
    · exact fun h g a x => ((h a x).and (g a x)).mono fun _ e => e.1.trans e.2

abbrev Atlas (n k : ℕ) := Quotient (relation n k)

def ofField (d : Charts n k) : Atlas n k := Quotient.mk _ d

lemma ofField_eq {d e : Charts n k} : ofField d = ofField e ↔ Equivalent d e :=
  Quotient.eq

variable (v : Fin (m + 1) → Fin (k + 1))

/-- Apply the same affine vertex map to both plaque endpoints. -/
def endpoints (T : Data n k) : Data n m :=
  fun s t => T (stdSimplex.map v s) (stdSimplex.map v t)

private def pointMap (p : Δ m × E n) : Δ k × E n :=
  (stdSimplex.map v p.1, p.2)

private def pairMap (p : Δ m × Δ m × E n) : Δ k × Δ k × E n :=
  (stdSimplex.map v p.1, stdSimplex.map v p.2.1, p.2.2)

omit [FiniteDirect.Regularity] in
private lemma point_cont : Continuous (pointMap (n := n) v) :=
  ((stdSimplex.continuous_map v).comp continuous_fst).prodMk continuous_snd

omit [FiniteDirect.Regularity] in
private lemma pair_cont : Continuous (pairMap (n := n) v) :=
  ((stdSimplex.continuous_map v).comp continuous_fst).prodMk
    ((point_cont v).comp continuous_snd)

omit [FiniteDirect.Regularity] in
lemma here_pull {T U : Data n k} {a : Δ m} {x : E n}
    (h : Here T U (stdSimplex.map v a) x) :
    Here (endpoints v T) (endpoints v U) a x :=
  ((pair_cont v).tendsto (a, a, x)).eventually h

/-- The ambient map is linear on barycentric coordinates and fixes
the Euclidean variable. On the simplex it restricts to the affine map. -/
def ambient (p : Parameters m × E n) : Parameters k × E n :=
  (FunOnFinite.linearMap ℝ ℝ v p.1, p.2)

lemma chart_pull {T : Data n k} {a : Δ m} {x : E n}
    (h : ChartAt T (stdSimplex.map v a) x) :
    ChartAt (endpoints v T) a x := by
  obtain ⟨φ, ψ, c⟩ := h
  have smooth : ContDiff ℝ FiniteDirect.order (ambient (n := n) v) :=
    ((FunOnFinite.linearMap ℝ ℝ v).toContinuousLinearMap.contDiff.comp
      contDiff_fst).prodMk contDiff_snd
  refine ⟨φ ∘ ambient v, ψ ∘ ambient v, ?_, c.center, ?_, ?_⟩
  · obtain ⟨W, ho, hw, dφ, dψ⟩ := c.smooth
    exact ⟨ambient v ⁻¹' W, ho.preimage smooth.continuous, hw,
      dφ.comp smooth.contDiffOn (Set.mapsTo_preimage _ _),
      dψ.comp smooth.contDiffOn (Set.mapsTo_preimage _ _)⟩
  · exact ((point_cont v).tendsto (a, x)).eventually c.inverse
  · exact ((pair_cont v).tendsto (a, a, x)).eventually c.transport

/-- Pull back the center, then the two independent moving parameters. -/
def pullField (d : Charts n k) : Charts n m where
  maps a x := endpoints v (d.maps (stdSimplex.map v a) x)
  chart _ _ := chart_pull v (d.chart _ _)
  agreement a x := by
    filter_upwards [((point_cont v).tendsto (a, x)).eventually
      (d.agreement (stdSimplex.map v a) x)] with p hp
    exact here_pull v hp
  exterior := by
    obtain ⟨R, h⟩ := d.exterior
    exact ⟨R, fun _ x hx => here_pull v (h _ x hx)⟩

lemma equivalent_pull {d e : Charts n k} (h : Equivalent d e) :
    Equivalent (pullField v d) (pullField v e) :=
  fun _ x => here_pull v (h _ x)

private lemma fields_ext {d e : Charts n k} (h : d.maps = e.maps) : d = e := by
  cases d
  cases e
  cases h
  rfl

lemma pullField_id (d : Charts n k) : pullField id d = d := by
  apply fields_ext
  funext a x s t
  simp only [pullField, endpoints, stdSimplex.map_id_apply]

lemma pullField_comp (w : Fin (j + 1) → Fin (m + 1)) (d : Charts n k) :
    pullField w (pullField v d) = pullField (v ∘ w) d := by
  apply fields_ext
  funext a x s t
  simp only [pullField, endpoints, stdSimplex.map_comp_apply]

def pull : Atlas n k → Atlas n m :=
  Quotient.map (pullField v) fun _ _ h => equivalent_pull v h

lemma pull_ofField (d : Charts n k) : pull v (ofField d) = ofField (pullField v d) := rfl

lemma pull_id (a : Atlas n k) : pull id a = a := by
  obtain ⟨d, rfl⟩ := Quotient.exists_rep a
  exact congrArg ofField (pullField_id d)

lemma pull_comp (w : Fin (j + 1) → Fin (m + 1)) (a : Atlas n k) :
    pull w (pull v a) = pull (v ∘ w) a := by
  obtain ⟨d, rfl⟩ := Quotient.exists_rep a
  exact congrArg ofField (pullField_comp v w d)

/-- Simplices are atlases of compactly supported transverse plaques,
with all face and degeneracy operators induced by pullback. -/
def space (n : ℕ) : SSet.{0} where
  obj i := Atlas n i.unop.len
  map f := ↾(pull f.unop.toOrderHom)
  map_id _ := ConcreteCategory.hom_ext _ _ fun a => pull_id a
  map_comp f g := ConcreteCategory.hom_ext _ _ fun a =>
    (pull_comp f.unop.toOrderHom g.unop.toOrderHom a).symm

end FiniteAtlasTools
