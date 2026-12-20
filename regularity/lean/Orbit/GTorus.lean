import Orbit.GStair
import Orbit.GBlend
import Orbit.GCorners
import Orbit.GFaces
import Orbit.GRead

/-! # A compact transport cycle reading as the alternating bar torus -/
noncomputable section
namespace HTOrbit.G
open FiniteOrderTools.Strip
variable {d : Shape}

/-- Reading the successive vertex ratios on one staircase gives its ordered colors. -/
theorem read_one {f : Colors d} (V : Corners f) (ha : Apart f)
    (σ : Order d) {t : J d d.p} (h : Affine (V.v σ) t) :
    readLin d d.p ((toPlots d).push d.p ((joint d).gen t)) =
      Finsupp.single (f ∘ σ) 1 := by
  erw [(toPlots d).push_gen (k := d.p) t]
  have e : consecutive (forget t) = f ∘ σ := by
    funext i
    rw [consecutive,h.ratio_eq]
    exact V.ratio ha σ i
  exact (read_gen (forget t)).trans (by rw [e])

/-- The full cube has joint finite regularity and a common support bound.
Its readout has the signs of the bar torus with no normalizing factor. -/
theorem realize (d : Shape) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f : Colors d, Apart f →
      (∀ i, Critical.Small (d.d+1) 1 δ (f i)) →
      ∃ z : (joint d).Ch d.p, Closed (joint d) d.p z ∧
        readLin d d.p ((toPlots d).push d.p z) = M.torus f := by
  obtain ⟨η,hη,make⟩ := affine_exists d d.p
  obtain ⟨δ,hδ,vertices⟩ := small_corners d η hη
  refine ⟨δ,hδ,?_⟩
  intro f ha hf
  obtain ⟨V,hV⟩ := vertices f ha hf
  choose t ht using fun σ => make (V.v σ) (hV σ)
  refine ⟨stair t, stair_cycle ht (fun σ => ⟨f (σ 0),V.ends ha σ⟩) V.inside,?_⟩
  rw [stair,M.torus,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [map_zsmul,map_zsmul]
  exact congrArg (fun y => (Equiv.Perm.sign σ : ℤ) • y) (read_one V ha σ (ht σ))

#print axioms realize
end HTOrbit.G
