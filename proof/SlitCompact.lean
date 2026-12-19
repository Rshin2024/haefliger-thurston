import SlitTests

/-!
# The compact inclusion on the smooth tail

Reading vertices intertwines the actual inclusion of compact plots
with the inclusion of compact normalized bar chains. The smooth
comparison thus comes from the actual map on plots.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Filter AffinePlot Placement.Linear Refinement Tail

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a : Weight I} {X Y : Medium a E} {n : ℕ}
  {A : Subgroup (ambient a E)} [A.Normal]

namespace Medium

theorem vertex_bijective (X : Medium a E) (n : ℕ) :
    Function.Bijective (X.observations.evaluate.map (n+1)) := by
  constructor
  · apply (X.observations.evaluate.map_injective_iff _).mpr
    rintro z hz ⟨y,hy,he⟩
    refine ⟨X.drawing.lift (n+2) y - X.homotopy z,
      AddSubgroup.sub_mem _ (X.lift_grade hy.1)
        (X.homotopy_grade (X.model.grade_le _ hz.1)),?_⟩
    have e := X.homotopy_boundary hz.1
    rw [show X.model.d z = 0 from hz.2,map_zero,add_zero] at e
    change Bar.diff _ y = X.observations.vertices z at he
    change X.model.d _ = z
    rw [map_sub,Medium.lift_boundary,he,e,sub_sub_cancel]
  apply (X.observations.evaluate.map_surjective_iff _).mpr
  intro z hz
  refine ⟨X.drawing.lift (n+1) z,⟨X.lift_grade hz.1.1,?_⟩,?_⟩
  · change X.model.d (X.drawing.lift _ z) = 0
    rw [Medium.lift_boundary,show Bar.diff _ z = 0 from hz.2,map_zero]
  change X.observations.vertices (X.drawing.lift _ z) - z ∈ _
  rw [X.vertex_lift hz.1.1,sub_self]
  exact AddSubgroup.zero_mem _

def comparison (X : Medium a E) (n : ℕ) :
    X.model.complex.H (n+1) ≃+ Bar.ReducedH X.val (n+1) :=
  AddEquiv.ofBijective (X.observations.evaluate.map (n+1)) (X.vertex_bijective n)

def inclusion (h : X.val ≤ Y.val) : Model.Map X.model Y.model where
  f x := ⟨Subgroup.inclusion h ∘ x.val,x.good,by rw [Function.comp_apply,x.based,map_one]⟩
  based _ := Observations.Label.ext (fun _ => map_one _)
  pull x v := by
    apply Observations.Label.ext
    intro t
    rfl

lemma read_inclusion (h : X.val ≤ Y.val) (z : X.model.A) :
    Y.observations.vertices ((inclusion h).linear z) =
      Bar.push (Subgroup.inclusion h) (X.observations.vertices z) := by
  apply Model.on_gen (f:=Y.observations.vertices.comp (inclusion h).linear)
    (g:=(Bar.push (Subgroup.inclusion h)).comp X.observations.vertices)
  intro k x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Model.Map.linear_gen,
    Observations.vertex_gen,Observations.vertex_gen]
  change Bar.gen (List.ofFn ((inclusion h).f x).vertices) =
    Bar.push _ (Bar.gen (List.ofFn x.vertices))
  rw [Bar.push_gen,List.map_ofFn]
  rfl

end Medium

namespace TestMap

def compactMedium (h : Compatible A) : Medium a E := ⟨A,h.closed⟩

def inside (h : Compatible A) (e : A ≤ X.val) :
    Model.Map (compactMedium h).model X.model :=
  Medium.inclusion (X:=compactMedium h) (Y:=X) e

lemma inside_image (h : Compatible A) (e : A ≤ X.val) (x : (compactMedium h).Plot n) :
    (X.observations.project (QuotientGroup.mk' (A.subgroupOf X.val))).f ((inside h e).f x) =
      (unconstrained I (X.val ⧸ A.subgroupOf X.val)).model.base n := by
  apply Observations.Label.ext
  intro t
  exact (QuotientGroup.eq_one_iff _).mpr (x.val t).property

def smoothInclusion (h : Compatible A) (e : A ≤ X.val) :
    Assembly.ChainMap (compactMedium h).model.complex (relative (compact X h)).C where
  f := (inside h e).linear
  commute _ _ _ := (inside h e).commute _
  grade n z hz := by
    refine ⟨(inside h e).grade hz,AddSubgroup.mem_iInf.mpr ?_⟩
    intro j
    apply map_of_span _ (show z ∈ (compactMedium h).model.grade n from hz)
    rintro _ ⟨x,rfl⟩
    change (X.observations.project (QuotientGroup.mk' (A.subgroupOf X.val))).linear
      ((inside h e).linear (Model.red x)) = 0
    rw [Model.Map.linear_red,Model.Map.linear_red,inside_image]
    exact Model.red_base _ _

lemma inclusion_square (h : Compatible A) (e : A ≤ X.val)
    (x : (compactMedium h).model.complex.H (n+1)) :
    identify _ (compact_eq X h) n ((smoothInclusion h e).map (n+1) x) =
      Discrete.inclusion (A.subgroupOf X.val) (n+1)
        (Bar.rmap (Subgroup.subgroupOfEquivOfLe e).symm.toMonoidHom (n+1)
          ((compactMedium h).comparison n x)) := by
  obtain ⟨v,rfl⟩ := (compactMedium h).model.complex.cls_surj _ x
  rw [Assembly.ChainMap.map_cls]
  apply identify_cls
  have k := Medium.read_inclusion (X:=compactMedium h) (Y:=X) e v.val
  change _ = Bar.push (A.subgroupOf X.val).subtype
    (Bar.push (Subgroup.subgroupOfEquivOfLe e).symm.toMonoidHom _)
  rw [Bar.push_comp]
  exact k

theorem inclusion_bijective (h : Compatible A) (e : A ≤ X.val)
    (hh : Function.Bijective (Discrete.inclusion (A.subgroupOf X.val) (n+1))) :
    Function.Bijective ((smoothInclusion h e).map (n+1)) := by
  let L := identify _ (compact_eq X h) n
  let R := (compactMedium h).comparison n
  let f := Bar.rmap (Subgroup.subgroupOfEquivOfLe e).symm.toMonoidHom (n+1)
  have he : ⇑((smoothInclusion h e).map (n+1)) = ⇑L.symm ∘
      (Discrete.inclusion (A.subgroupOf X.val) (n+1)) ∘ f ∘ R := by
    funext x
    apply L.injective
    rw [Function.comp_apply,L.apply_symm_apply]
    exact inclusion_square h e x
  rw [he]
  exact L.symm.bijective.comp (hh.comp
    ((rmap_bijective (Subgroup.subgroupOfEquivOfLe e).symm _).comp R.bijective))

end TestMap
end HaefligerThurston.ThinArray.Slit
