import Range.BCuts
import Range.BMask
import Range.LChart
import Range.LRestrict

/-! Naturality of the clopen projections under an injective change of chart. -/
noncomputable section
namespace HTRange.Refines
open FiniteTransport FiniteOrderTools.Placement.Linear FiniteOrderTools.Refinement

variable {n r : ℕ} {U V : Set (E n)} {ι κ : Type} [Finite ι] [Finite κ]
  {P : Partition U ι} {Q : Partition V κ}

/-- A target atom either lies over a single source atom or misses the whole image. -/
private theorem mixed_of_keep {f : E n → E n} (h : Refines P Q f) (M : Marks)
    (T : Model.Map (Z n r M U) (Z n r M V))
    {m : ℕ} {x : (Z n r M U).A} (hx : x ∈ (Z n r M U).grade m)
    (hc : ∀ S, T.linear (((P.cuts r M).keep S).linear x) =
      ((Q.cuts r M).keep (h.imageMask S)).linear (T.linear x))
    (hm : (P.cuts r M).Mixed x) : (Q.cuts r M).Mixed (T.linear x) := by
  intro j
  have hy := T.grade hx
  by_cases hj : j ∈ h.imageMask Set.univ
  · obtain ⟨i, _, hi⟩ := hj
    have hj' : j ∈ h.imageMask {i} := ⟨i, rfl, hi⟩
    have hz := (hc {i}).symm
    rw [hm i, map_zero] at hz
    have he := (Q.cuts r M).inter {j} (h.imageMask {i}) hy
    rw [Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hj'), hz, map_zero] at he
    exact he.symm
  · have htop := hc Set.univ
    rw [(P.cuts r M).all hx] at htop
    have hnone : {j} ∩ h.imageMask Set.univ = ∅ := by
      ext l
      by_cases hl : l = j
      · subst j
        simp [hj]
      · simp [hl]
    have he := (Q.cuts r M).inter {j} (h.imageMask Set.univ) hy
    rw [hnone, (Q.cuts r M).empty hy, ← htop] at he
    exact he

private theorem keep_of_labels {f : E n → E n} (h : Refines P Q f)
    (M : Marks) (T : Model.Map (Z n r M U) (Z n r M V)) (S : Set ι)
    (hrg : Q.region (h.imageMask S) = f '' (P.region S))
    (hn : (∀ a ∈ U, f a ∈ Q.region (h.imageMask S) ↔ a ∈ P.region S) →
      ∀ {k} (z : ZObj n r M U k),
        (zKeep n r M (Q.region_split (h.imageMask S))).f (T.f z) =
          T.f ((zKeep n r M (P.region_split S)).f z))
    {m : ℕ} {x : (Z n r M U).A} (hx : x ∈ (Z n r M U).grade m) :
    T.linear (((P.cuts r M).keep S).linear x) =
      ((Q.cuts r M).keep (h.imageMask S)).linear (T.linear x) := by
  have hs (a : E n) (ha : a ∈ U) : f a ∈ Q.region (h.imageMask S) ↔ a ∈ P.region S := by
    rw [hrg]
    constructor
    · rintro ⟨b,hb,he⟩
      exact (h.inj (P.region_sub S hb) ha he) ▸ hb
    · exact fun he => Set.mem_image_of_mem _ he
  rw [P.cuts_keep, Q.cuts_keep]
  apply eq_of_span
    (f := T.linear.comp (zKeep n r M (P.region_split S)).linear)
    (g := (zKeep n r M (Q.region_split (h.imageMask S))).linear.comp T.linear) _ hx
  rintro _ ⟨z,rfl⟩
  simp only [AddMonoidHom.comp_apply, Model.Map.linear_red, hn hs z]

variable {F : ChartOn r Unit U}

theorem chart_keep (h : Refines P Q (F.f ())) (hr : 1 ≤ r) (M : Marks)
    (S : Set ι) {m : ℕ} {x : (Z n r M U).A} (hx : x ∈ (Z n r M U).grade m) :
    (zChart hr M F h.into).linear (((P.cuts r M).keep S).linear x) =
      ((Q.cuts r M).keep (h.imageMask S)).linear ((zChart hr M F h.into).linear x) := by
  refine keep_of_labels h M _ S (h.region_imageMask S) ?_ hx
  intro hs k z
  induction z using Quotient.inductionOn with
  | _ v =>
    obtain ⟨y,hy,ey⟩ := zChart_spec hr F h.into v
    obtain ⟨w,hw,ew⟩ := zChart_spec hr F h.into
      ((v.restrict (P.region_split S)).incl (P.region_split S).sub)
    erw [ey]
    exact ((hy.acts.keep_eq (P.region_split S) (Q.region_split (h.imageMask S)) hs
        hw.acts).symm).trans ew.symm

theorem chart_mixed (h : Refines P Q (F.f ())) (hr : 1 ≤ r) (M : Marks)
    {m : ℕ} {x : (Z n r M U).A} (hx : x ∈ (Z n r M U).grade m)
    (hm : (P.cuts r M).Mixed x) :
    (Q.cuts r M).Mixed ((zChart hr M F h.into).linear x) :=
  mixed_of_keep h M _ hx (fun S => h.chart_keep hr M S hx) hm

end HTRange.Refines

