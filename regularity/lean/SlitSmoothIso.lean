import SlitProjection

/-!
# Smooth and discrete tail comparison for arbitrary simultaneous tests

Vertex evaluation is an integral homology isomorphism in every
positive degree, without a prior vanishing assumption.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.TestMap
open AffinePlot Placement.Linear Refinement Tail

variable {I E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a : Weight I} {X : Medium a E} (F : J → TestMap X) {n : ℕ}

theorem lift_cycle {z : Bar X.val} (hz : z ∈ (targetComplex F).cycles (n+1)) :
    X.drawing.lift (n+1) z ∈ (relative F).C.cycles (n+1) ∧
      (read F).f (X.drawing.lift (n+1) z) = z := by
  refine ⟨⟨lift_grade F hz.1,?_⟩,X.vertex_lift hz.1.1⟩
  change X.model.d (X.drawing.lift _ z) = 0
  rw [Medium.lift_boundary,show Bar.diff _ z = 0 from hz.2,map_zero]

theorem recover {z : X.model.A} (hz : z ∈ (relative F).C.cycles (n+1))
    {y : Bar X.val} (hy : y ∈ (targetComplex F).chain (n+2))
    (he : Bar.diff _ y = X.observations.vertices z) :
    z ∈ (relative F).C.bounds (n+1) := by
  refine ⟨X.drawing.lift (n+2) y - X.homotopy z,
    AddSubgroup.sub_mem _ (lift_grade F hy) (homotopy_grade F hz.1),?_⟩
  have e := X.homotopy_boundary hz.1.1
  rw [show X.model.d z = 0 from hz.2,map_zero,add_zero] at e
  change X.model.d _ = z
  rw [map_sub,Medium.lift_boundary,he,e,sub_sub_cancel]

theorem read_bijective (n : ℕ) : Function.Bijective ((read F).map (n+1)) := by
  constructor
  · apply ((read F).map_injective_iff _).mpr
    rintro z hz ⟨y,hy,he⟩
    exact recover F hz hy he
  apply ((read F).map_surjective_iff _).mpr
  intro z hz
  obtain ⟨h,e⟩ := lift_cycle F hz
  exact ⟨_,h,by rw [e,sub_self];exact AddSubgroup.zero_mem _⟩

def comparison (n : ℕ) : (relative F).C.H (n+1) ≃+ Bar.Homology (tests F) (n+1) :=
  AddEquiv.ofBijective ((read F).map (n+1)) (read_bijective F n)

lemma comparison_cls (x : (relative F).C.cycles (n+1)) :
    comparison F n ((relative F).C.cls _ x) =
      Bar.cls _ _ ((read F).cyc (n+1) x) := rfl

theorem vanishes_iff (n : ℕ) : Subsingleton ((relative F).C.H (n+1)) ↔
    Subsingleton (Bar.Homology (tests F) (n+1)) :=
  (comparison F n).toEquiv.subsingleton_congr

theorem vertex_zero : Subsingleton ((relative F).C.H 0) := by
  apply ((relative F).C.vanishes 0).mpr
  intro z hz
  have he : z ∈ X.model.grade 0 := hz.1.1
  rw [Model.grade_zero,AddSubgroup.mem_bot] at he
  rw [he]
  exact AddSubgroup.zero_mem _

end HaefligerThurston.ThinArray.Slit.TestMap
