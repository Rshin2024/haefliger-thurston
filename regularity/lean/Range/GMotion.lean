import Range.GCenterExact
import Range.GData
import Mathlib.Topology.UrysohnsLemma

/-! # Shrinking the pieces before moving their centers

The first half of the cutoff shrinks the pieces with the old centers
fixed. On the second half the size stays uniformly small, so the matched
centers control the separation of the image pieces.
-/
noncomputable section
namespace HTRange.Geo
open FiniteTransport Set Filter Metric
open scoped Topology

variable {n h m r : ℕ} {K : Set (E n)} {F : Field r h K} {P : Pieces m K}

private lemma closed_rim (h : ℕ) : IsClosed (rim h) := by
  have e : rim h = ⋃ i : Fin (h+1), {t : Δ h | t.val i = 0} := by
    ext t
    simp [rim]
  rw [e]
  exact isClosed_iUnion_of_finite fun i =>
    isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const

private lemma Collar.center_inj (D : Collar F P) (t : Δ h) (ht : t ∈ D.S) :
    Function.Injective (fun i => F.f t (P.c i)) := by
  have hc (i : Fin m) : P.c i ∈ closedBall (P.c i) (P.R i) :=
    mem_closedBall_self (P.pos i).le
  have hm (i : Fin m) : P.c i ∈ ⋃ j, closedBall (P.c j) (P.R j) :=
    mem_iUnion.mpr ⟨i,hc i⟩
  intro i j he
  by_contra hij
  have e := D.inj t ht (hm i) (hm j) he
  exact Set.disjoint_left.mp (P.sep hij) (hc i) (by rw [e]; exact hc j)

/-- One scale fits the whole closed parameter simplex and all pairs. -/
private lemma Collar.small_scale (D : Collar F P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, ε ∈ Ioc (0:ℝ) 1 ∧ ∀ t i j,
      ε * ((D.lam t i + D.η) * P.R i) + ε * ((D.lam t j + D.η) * P.R j) < δ := by
  let J (z : Δ h × ℝ) (i : Fin m) := z.2 * ((D.lam z.1 i + D.η) * P.R i)
  have hJ (i : Fin m) : Continuous (fun z => J z i) :=
    continuous_snd.mul ((((D.cont i).comp continuous_fst).add continuous_const).mul continuous_const)
  let U := {z : Δ h × ℝ | ∀ i j, J z i + J z j < δ}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (isOpen_lt ((hJ i).add (hJ j)) continuous_const).eventually_mem (hz i j)
  have sub : (univ : Set (Δ h)) ×ˢ ({0} : Set ℝ) ⊆ U := by
    rintro ⟨t,a⟩ ⟨_,ha⟩
    change a = 0 at ha
    subst a
    intro i j
    simpa only [J, zero_mul, add_zero] using hδ
  obtain ⟨V,W,_,hw,hv,h₀,hu⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton ho sub
  obtain ⟨a,ha,hs⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (h₀ (mem_singleton 0)))
  let ε := min (a/2) 1
  have hp : 0 < ε := lt_min (half_pos ha) zero_lt_one
  have hm : ε ∈ ball (0 : ℝ) a := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hp]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self ha)
  exact ⟨ε,⟨hp,min_le_right _ _⟩,fun t =>
    hu (show (t,ε) ∈ V ×ˢ W from ⟨hv (mem_univ t),hs hm⟩)⟩

/-- A continuous two-stage motion with the original data on the rim. -/
theorem Collar.motion (D : Collar F P) (hh : h < n) : Nonempty (Motion D) := by
  have disj : Disjoint (rim h) (interior D.S)ᶜ :=
    Set.disjoint_left.mpr fun _ ht hn => hn (D.around ht)
  obtain ⟨u,hu₀,hu₁,hu⟩ := exists_continuous_zero_one_of_isClosed (closed_rim h)
    isOpen_interior.isClosed_compl disj
  let v (t : Δ h) := max 0 (2 * u t - 1)
  have cv : Continuous v :=
    continuous_const.max ((continuous_const.mul u.continuous).sub continuous_const)
  have hv (t) : v t ∈ Icc (0:ℝ) 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (by linarith [(hu t).2])⟩
  have core (t) (ht : v t < 1) : t ∈ D.S := by
    apply interior_subset
    by_contra hn
    have e : u t = 1 := hu₁ hn
    have hlow : 2 * u t - 1 ≤ v t := le_max_right _ _
    linarith
  let c (t : Δ h) (i : Fin m) := F.f t (P.c i)
  have hc (i) : Continuous (fun t => c t i) :=
    F.jets.value.comp (continuous_id.prodMk (continuous_const (y := P.c i)))
  obtain ⟨b,cb,hb,hzero⟩ := match_centers hh c hc v cv hv D.S D.compact core D.center_inj
  obtain ⟨δ,hδ,hgap⟩ := gap b cb univ isCompact_univ (fun t _ => hb t)
  obtain ⟨ε,hε,hsmall⟩ := D.small_scale hδ
  let s (t : Δ h) := ε + max 0 (1 - 2 * u t) * (1 - ε)
  have cs : Continuous s := continuous_const.add ((continuous_const.max
    (continuous_const.sub (continuous_const.mul u.continuous))).mul continuous_const)
  have hs (t) : s t ∈ Ioc (0:ℝ) 1 := by
    have h₁ : 0 ≤ max 0 (1 - 2 * u t) := le_max_left _ _
    have h₂ : max 0 (1 - 2 * u t) ≤ 1 := max_le zero_le_one (by linarith [(hu t).1])
    have he := sub_nonneg.mpr hε.2
    exact ⟨add_pos_of_pos_of_nonneg hε.1 (mul_nonneg h₁ he),
      (add_le_add_right (mul_le_of_le_one_left he h₂) ε).trans (by linarith)⟩
  refine ⟨⟨b,cb,v,cv,hv,core,fun t ht i => congrFun (hzero t ht) i,s,cs,hs,?_,?_⟩⟩
  · intro t ht
    have e : u t = 0 := hu₀ ht
    unfold v s
    rw [e]
    norm_num
  · intro t ht i j hij
    have hu' : 0 < 2 * u t - 1 := (lt_max_iff.mp ht).resolve_left (lt_irrefl _)
    have e : s t = ε := by
      unfold s
      rw [max_eq_left (by linarith : 1 - 2 * u t ≤ 0),zero_mul,add_zero]
    rw [e]
    exact (hsmall t i j).trans (hgap t (mem_univ t) i j hij)

end HTRange.Geo
