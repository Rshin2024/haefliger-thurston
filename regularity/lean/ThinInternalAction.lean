import ThinInternalChart

/-!
# The action of noncompact changes of spatial coordinates on arrays

A fixed-rate stage requires control only at that rate. The underlying
action of each change of coordinates is defined on unrestricted germs.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid Filter Metric Real Set

variable {I E D P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {A B : I → ℝ} {a b : Weight I} {w v : Witness a} {F : I → Spatial E}

def Cost (A : I → ℝ) (F : I → Spatial E) :=
  ∀ (R : ℝ), 0 ≤ R → ∀ n, ∃ h k : I → ℝ, Moderate A h ∧ Moderate A k ∧
    (∀ i, ∀ y ∈ closedBall 0 R, At (fderiv ℝ (F i).perm) n y (h i)) ∧
    (∀ i, ∀ y ∈ closedBall 0 R, At (fderiv ℝ (F i).perm.symm) n ((F i).perm y) (k i))

lemma Cost.raise (h : Cost A F) (hb : ∀ i, 0 ≤ B i)
    (he : ∀ᶠ i in cofinite, A i ≤ B i) : Cost B F := by
  intro R hr n
  obtain ⟨u,v,hu,hv,au,av⟩ := h R hr n
  exact ⟨_,_,moderate_raise hu hb he,moderate_raise hv hb he,au,av⟩

variable [ProperSpace E]

def rechart (F : I → Spatial E) (x : I → Diff E) := fun i => (F i).action (x i)

def germAction (F : I → Spatial E) :
    Germ (cofinite : Filter I) (Diff E) →* Germ (cofinite : Filter I) (Diff E) where
  toFun := Germ.map₂ (fun e : Spatial E => ⇑e.action) (F : Germ cofinite (Spatial E))
  map_one' := by
    change germ (rechart F 1) = germ (1 : I → Diff E)
    exact congrArg germ (funext fun _ => map_one _)
  map_mul' x y := by
    induction x, y using Germ.inductionOn₂ with
    | _ x y =>
      change germ (rechart F (x*y)) = germ (rechart F x * rechart F y)
      exact congrArg germ (funext fun _ => map_mul _ _ _)

lemma germAction_apply (F : I → Spatial E) (x : I → Diff E) :
    germAction F (germ x) = germ (rechart F x) := rfl

lemma Cost.decay (h : Cost w.val F) {x : I → Diff E} (hx : Decays w.val x)
    {R : ℝ} (hr : 0 ≤ R) (hs : ∀ i, Fixes (closedBall 0 R) (x i)) :
    Decays w.val (rechart F x) := by
  intro n
  obtain ⟨ε,hε,hx'⟩ := hx n
  obtain ⟨u,v,hu,hv,he,hg⟩ := h R hr n
  exact ⟨_,loss_rapid w.nonneg hu hv hε (fun i => (hx' i).nonneg) n,fun i =>
    (F i).estimate (hx' i) isClosed_closedBall (convex_closedBall ..) (hs i)
      (hu.1 _) (hv.1 _) (he i) (hg i)⟩

variable {φ : I → Spatial (D × P)}

def Boxes (w v : Witness a) (φ : I → Spatial (D × P)) :=
  ∀ R : ℝ, 0 ≤ R → ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ i in cofinite,
    MapsTo (φ i).perm (box D P (w.val i) R) (box D P (v.val i) S)

def Adapts (w : Witness a) (φ : I → Spatial (D × P)) :=
  ∃ v : Witness a, v.val ≤ w.val ∧ Boxes w v φ

structure Motion (a : Weight I) (φ : I → Spatial (D × P)) : Prop where
  cost : Cost a.val φ
  adapt : ∀ w : Witness a, Adapts w φ

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] in
lemma over_eventual {x : I → Diff (D × P)} (h : Both w.val x) {R : ℝ} (hr : 0 ≤ R)
    (he : ∀ᶠ i in cofinite, Fixes (box D P (w.val i) R) (x i)) : Over w x := by
  choose S hs hS using fun i => ThinArray.fits (x i) (w.val i) (w.nonneg i)
  obtain ⟨r,hb⟩ := ((eventually_cofinite.mp he).image S).exists_le
  refine ⟨h,max R r,hr.trans (le_max_left ..),?_⟩
  intro i
  by_cases e : Fixes (box D P (w.val i) R) (x i)
  · exact fixes_le e (box_le le_rfl hr (le_max_left ..))
  · exact fixes_le (hS i) (box_le le_rfl (hs i) ((hb _ ⟨i,e,rfl⟩).trans (le_max_right ..)))

lemma change_over {x : I → Diff (D × P)} (h : Cost w.val φ) (hv : v.val ≤ w.val)
    (hb : Boxes w v φ) (hx : Over w x) : Over v (rechart φ x) := by
  obtain ⟨R,hr,hR⟩ := hx.supports
  obtain ⟨S,hs,hS⟩ := hb R hr
  have hd := h.decay hx.decay.1 hr (fun i => fixes_le (hR i) (box_ball (w.nonneg _) hr))
  apply over_eventual ((hd.both w.diverge).along id hv) hs
  filter_upwards [hS] with i hi
  exact (φ i).fixes (hR i) hi

lemma Motion.arrays (h : Motion a φ) (x : ThinArray.arrays a D P) :
    rechart φ x.val ∈ ThinArray.arrays a D P := by
  obtain ⟨w,hw⟩ := arrays_iff.mp x.property
  obtain ⟨v,hv,e⟩ := h.adapt w
  exact ⟨v,change_over (h.cost.raise w.nonneg w.faster.eventually_le) hv e hw⟩

def Motion.induce (h : Motion a φ) : tails a D P →* tails a D P :=
  ((germAction φ).comp (tails a D P).subtype).codRestrict _ (fun u => by
    obtain ⟨x,rfl⟩ := project_surjective a D P u
    exact Subgroup.mem_map.mpr ⟨_,h.arrays x,rfl⟩)

def onStage (h : Cost w.val φ) (he : Adapts w φ) : fixed w D P →* tails a D P :=
  ((germAction φ).comp (fixed w D P).subtype).codRestrict _ (fun u => by
    obtain ⟨x,hx,rfl⟩ := fixed_out u
    obtain ⟨v,hv,e⟩ := he
    exact Subgroup.mem_map.mpr ⟨_,⟨v,change_over h hv e hx⟩,rfl⟩)

end HaefligerThurston.ThinArray.Internal
