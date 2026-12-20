import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Mathlib.Topology.Homotopy.Equiv

/-!
# Homotopy equivalences on the singular homology used in Result.Exact

The singular cylinder comparison uses the interval simplex of
Mathlib.AlgebraicTopology.SimplicialSet.TopAdj.
-/
noncomputable section
namespace RegularityProfile.Ortho
open CategoryTheory Limits MonoidalCategory
universe v u

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X,Y)}

private def cylinder (H : f.Homotopy g) :
    (TopCat.of X ⊗ TopCat.I) ⟶ TopCat.of Y :=
  TopCat.ofHom ⟨fun p => H (TopCat.I.homeomorph p.2, p.1),
    H.continuous.comp ((TopCat.I.homeomorph.continuous.comp continuous_snd).prodMk
      continuous_fst)⟩

private lemma cylinder_start (H : f.Homotopy g) :
    TopCat.ι₀ ≫ cylinder H = TopCat.ofHom f := by
  ext x
  exact H.apply_zero x

private lemma cylinder_end (H : f.Homotopy g) :
    TopCat.ι₁ ≫ cylinder H = TopCat.ofHom g := by
  ext x
  exact H.apply_one x

def singularHomotopy (H : f.Homotopy g) :
    SSet.Homotopy (TopCat.toSSet.map (TopCat.ofHom f)) (TopCat.toSSet.map (TopCat.ofHom g)) where
  h := _ ◁ SSet.stdSimplex.toSSetObjI ≫ Functor.LaxMonoidal.μ TopCat.toSSet _ _ ≫
    TopCat.toSSet.map (cylinder H)
  h₀ := by simp [← Functor.map_comp, cylinder_start]
  h₁ := by simp [← Functor.map_comp, cylinder_end]
  rel := by ext _ ⟨⟨_, ⟨⟩⟩, _⟩

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasCoproducts.{0} D]
  [CategoryWithHomology D] (R : D) (i : ℕ)

private lemma singular_inverse (f : C(X,Y)) (g : C(Y,X))
    (h : (g.comp f).Homotopic (ContinuousMap.id X)) :
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom f)) R i ≫
    SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom g)) R i = 𝟙 _ := by
  obtain ⟨H⟩ := h
  rw [← SSet.homologyMap_comp, ← Functor.map_comp]
  have eq := (singularHomotopy H).congr_homologyMap R i
  change SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom (g.comp f))) R i = _
  rw [eq]
  change SSet.homologyMap (TopCat.toSSet.map (𝟙 (TopCat.of X))) R i = _
  rw [TopCat.toSSet.map_id, SSet.homologyMap_id]

def singularIso (e : ContinuousMap.HomotopyEquiv X Y) :
    (TopCat.toSSet.obj (TopCat.of X)).homology R i ≅
    (TopCat.toSSet.obj (TopCat.of Y)).homology R i where
  hom := SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom e.toFun)) R i
  inv := SSet.homologyMap (TopCat.toSSet.map (TopCat.ofHom e.invFun)) R i
  hom_inv_id := singular_inverse R i _ _ e.left_inv
  inv_hom_id := singular_inverse R i _ _ e.right_inv

end RegularityProfile.Ortho
