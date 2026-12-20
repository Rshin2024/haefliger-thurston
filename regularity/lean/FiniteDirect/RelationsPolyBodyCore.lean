import FiniteDirect.RelationsSphere
import FiniteDirect.RelationsPolyNatural
import FiniteDirect.RelationsPolySmooth

/-!
# Pasting singular simplex values over a compact polynomial image

A finite discrete parameter space times the simplex maps onto the
polynomial image. Its quotient property only requires the Hausdorff
property of the space of real marks.
-/
noncomputable section
namespace FiniteDirect.Recovery.Relations.Poly
open FiniteOrderTools Hur FiniteGerms FiniteTransport
open scoped Topology

variable {A Y : Type} [TopologicalSpace Y] {q k : ℕ}

/-- Descent over the image for any family whose values are determined by its marks. -/
theorem paste_of_detection [Fintype A] (g : A → C(Δ q,Y))
    (h : ∀ (a b : A) (x y : Δ q),
      marks g (g a) x.val = marks g (g b) y.val → g a x = g b y) :
    IsCompact (body g) ∧ ∃ F : C(↥(body g),Y),
      ∀ a (x : Δ q), F ⟨marks g (g a) x.val,body_mem g a x⟩ = g a x := by
  let _ : TopologicalSpace A := ⊥
  let _ : DiscreteTopology A := ⟨rfl⟩
  let u := fun z : A × Δ q => marks g (g z.1) z.2.val
  have hu : Continuous u :=
    continuous_prod_of_discrete_left.mpr fun a =>
      (marks_smooth g (g a)).continuous.comp continuous_subtype_val
  refine ⟨isCompact_range hu,?_⟩
  let π : C(A × Δ q,↥(body g)) :=
    ⟨fun z => ⟨u z,body_mem g z.1 z.2⟩,hu.subtype_mk _⟩
  have hp : Topology.IsQuotientMap π := by
    refine Topology.IsQuotientMap.of_surjective_continuous ?_ π.continuous
    rintro ⟨_, z, rfl⟩
    exact ⟨z,rfl⟩
  let v : C(A × Δ q,Y) :=
    ⟨fun z => g z.1 z.2,continuous_prod_of_discrete_left.mpr fun a => (g a).continuous⟩
  have he : Function.FactorsThrough v π := by
    rintro ⟨a,x⟩ ⟨b,y⟩ e
    exact h a b x y (congrArg Subtype.val e)
  exact ⟨hp.lift v he,fun a x => ContinuousMap.congr_fun (hp.lift_comp v he) (a,x)⟩

/-- Evaluation on every ordered face uses the very same map out of the body. -/
theorem paste_face (g : A → C(Δ (k+1),Y)) (F : C(↥(body g),Y))
    (hF : ∀ a (x : Δ (k+1)), F ⟨marks g (g a) x.val,body_mem g a x⟩ = g a x)
    (a : A) (i : Fin (k+2)) (x : Δ k) :
    ∃ h, F ⟨marks g ((Above.sing Y).face i (g a)) x.val,h⟩ =
      ((Above.sing Y).face i (g a)) x := by
  let y := stdSimplex.map i.succAbove x
  have he : marks g (g a) y.val = marks g ((Above.sing Y).face i (g a)) x.val :=
    marks_map g (g a) i.succAboveOrderEmb x
  refine ⟨he ▸ body_mem g a y,?_⟩
  exact (congrArg F (Subtype.ext he.symm)).trans (hF a y)

end FiniteDirect.Recovery.Relations.Poly
