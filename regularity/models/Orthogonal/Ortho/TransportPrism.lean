import FiniteCritical.HurPrism

/-!
# Uniqueness of the endpoint class for a moving boundary

The top of the prism deforms onto the image of the top under the retraction
to the bottom and sides. Its own rim remains fixed throughout.
-/

noncomputable section
namespace RegularityProfile.Ortho.Transport
open FiniteOrderTools.Hur
open scoped Topology unitInterval

variable {k : ℕ} {X : Type} [TopologicalSpace X]

private lemma retract_eq (s : I) (t : S k) (h : s = 0 ∨ Rim t) :
    (Prism.retract k (s,t)).val = (s,t) :=
  congrArg Subtype.val (Prism.retract_fixed ⟨(s,t),h⟩)

/-- Move the spatial coordinate to the shell while the time descends from
one to the height of the retracted point. -/
private def slide (k : ℕ) : C(I × S k, I × S k) where
  toFun p := (max (unitInterval.symm p.1) (Prism.retract k (1,p.2)).val.1,
    (Prism.retract k p).val.2)
  continuous_toFun := by
    refine Continuous.prodMk ?_ ((Prism.retract k).continuous.subtype_val.snd)
    exact (unitInterval.continuous_symm.comp continuous_fst).max
      (((Prism.retract k).continuous.comp (continuous_const.prodMk continuous_snd)).subtype_val.fst)

private lemma slide_zero (t : S k) : slide k (0,t) = (1,t) := by
  change (max (unitInterval.symm 0) (Prism.retract k (1,t)).val.1,
    (Prism.retract k (0,t)).val.2) = _
  rw [unitInterval.symm_zero, max_eq_left (show (Prism.retract k (1,t)).val.1 ≤ 1 from
    (Prism.retract k (1,t)).val.1.property.2), retract_eq _ _ (.inl rfl)]

private lemma slide_one (t : S k) : slide k (1,t) = (Prism.retract k (1,t)).val := by
  change (max (unitInterval.symm 1) (Prism.retract k (1,t)).val.1,
    (Prism.retract k (1,t)).val.2) = _
  rw [unitInterval.symm_one, max_eq_right (show 0 ≤ (Prism.retract k (1,t)).val.1 from
    (Prism.retract k (1,t)).val.1.property.1)]

private lemma slide_rim (s : I) (t : S k) (ht : Rim t) : slide k (s,t) = (1,t) := by
  change (max (unitInterval.symm s) (Prism.retract k (1,t)).val.1,
    (Prism.retract k (s,t)).val.2) = _
  rw [retract_eq _ _ (.inr ht), retract_eq _ _ (.inr ht)]
  exact Prod.ext (max_eq_right (unitInterval.symm s).property.2) rfl

private def lastFace {f g : C(S k,X)} (H : f.Homotopy g) : C(S k,X) :=
  ⟨fun t => H (Prism.retract k (1,t)).val, H.toContinuousMap.continuous.comp
    (((Prism.retract k).continuous.comp (continuous_const.prodMk continuous_id)).subtype_val)⟩

private theorem on_top {f g : C(S k,X)} (H : f.Homotopy g) :
    g.HomotopicRel (lastFace H) {t | Rim t} := by
  refine ⟨{
    toFun := fun p => H (slide k p)
    continuous_toFun := H.toContinuousMap.continuous.comp (slide k).continuous
    map_zero_left := fun t => ?_
    map_one_left := fun t => ?_
    prop' := fun s t ht => ?_ }⟩
  · rw [slide_zero, H.apply_one]
  · rw [slide_one]
    rfl
  · change H (slide k (s,t)) = g t
    rw [slide_rim s t ht, H.apply_one]

theorem common_start {f g h : C(S k,X)} (H : f.Homotopy g) (K : f.Homotopy h)
    (hs : ∀ s t, Rim t → H (s,t) = K (s,t)) :
    g.HomotopicRel h {t | Rim t} := by
  have he : lastFace H = lastFace K := by
    apply ContinuousMap.ext
    intro t
    change H (Prism.retract k (1,t)).val = K (Prism.retract k (1,t)).val
    generalize Prism.retract k (1,t) = v
    obtain ⟨⟨s,u⟩,hv⟩ := v
    change s = 0 ∨ Rim u at hv
    rcases hv with rfl | hv
    · exact (H.apply_zero u).trans (K.apply_zero u).symm
    · exact hs _ _ hv
  have hf := on_top H
  rw [he] at hf
  exact hf.trans (on_top K).symm

/-- The relative class at the bottom, together with the full trace on
the sides, determines the relative class at the top. -/
theorem moving_end {f g a b : C(S k,X)} (H : f.Homotopy a) (K : g.Homotopy b)
    (h : f.HomotopicRel g {t | Rim t}) (hs : ∀ s t, Rim t → H (s,t) = K (s,t)) :
    a.HomotopicRel b {t | Rim t} := by
  obtain ⟨P⟩ := h
  refine common_start ((ContinuousMap.Homotopy.refl f).trans H)
    (P.toHomotopy.trans K) ?_
  intro s t ht
  rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
  split
  · exact (P.eq_fst _ ht).symm
  · exact hs _ _ ht

end RegularityProfile.Ortho.Transport
