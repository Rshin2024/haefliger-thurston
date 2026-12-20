import FiniteDirect.Order
import FiniteDirect.FoldEndCap
import FiniteDirect.BoxSlab

/-! Quantifying the common fixed collars and cutting off motion near
the passive walls. -/
noncomputable section
namespace FiniteTransport.Box.Slab
open Filter Set
open scoped Topology ContDiff

variable {n : ℕ} (D : Slab n) {a b δ : ℝ} {L H : Prop}

def Deep (a b δ : ℝ) (L H : Prop) (x : E n) : Prop :=
  (∀ j ∈ D.walls, D.l j + δ < x j ∧ x j < D.u j - δ) ∧
  (L → a + δ < x D.r) ∧ (H → x D.r < b - δ)

lemma deep_open (a b : ℝ) (L H : Prop) :
    IsOpen {z : E n × ℝ | D.Deep a b z.2 L H z.1} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro z ⟨hs,hl,hh⟩
  have hc (j : Fin n) : Continuous fun v : E n × ℝ => v.1 j :=
    (PiLp.continuous_apply 2 _ _).comp continuous_fst
  have e₁ : ∀ᶠ v : E n × ℝ in 𝓝 z, ∀ j ∈ D.walls,
      D.l j + v.2 < v.1 j ∧ v.1 j < D.u j - v.2 := by
    apply (eventually_all_finset _).mpr
    intro j hj
    exact ((isOpen_lt (continuous_const.add continuous_snd) (hc j)).eventually_mem
      (hs j hj).1).and ((isOpen_lt (hc j) (continuous_const.sub continuous_snd)).eventually_mem
        (hs j hj).2)
  have e₂ : ∀ᶠ v : E n × ℝ in 𝓝 z, L → a + v.2 < v.1 D.r := by
    by_cases h : L
    · exact ((isOpen_lt (continuous_const.add continuous_snd) (hc D.r)).eventually_mem
        (hl h)).mono fun _ e _ => e
    exact Eventually.of_forall fun _ l => (h l).elim
  have e₃ : ∀ᶠ v : E n × ℝ in 𝓝 z, H → v.1 D.r < b - v.2 := by
    by_cases h : H
    · exact ((isOpen_lt (hc D.r) (continuous_const.sub continuous_snd)).eventually_mem
        (hh h)).mono fun _ e _ => e
    exact Eventually.of_forall fun _ l => (h l).elim
  exact e₁.and (e₂.and e₃)

lemma margin {U : Set (E n)} (ho : IsOpen U) (hu : (D.region a b L H ∅).B ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ D.body a b, x ∉ U → D.Deep a b δ L H x := by
  have hc := (D.compact a b).diff ho
  have sub : (D.body a b \ U) ×ˢ ({0} : Set ℝ) ⊆
      {z : E n × ℝ | D.Deep a b z.2 L H z.1} := by
    rintro ⟨x,t⟩ ⟨⟨hx,hn⟩,ht⟩
    change t = 0 at ht
    subst t
    have nb : x ∉ (D.region a b L H ∅).B := fun h => hn (hu h)
    change D.Deep a b 0 L H x
    simp only [Deep,add_zero,sub_zero]
    refine ⟨fun j hj => ?_,fun l => ?_,fun h => ?_⟩
    · have hm := hx.1 j (fun e => D.free (e ▸ hj))
      exact ⟨lt_of_le_of_ne hm.1 (fun e => nb ⟨hx,Or.inl ⟨j,hj,Or.inl e.symm⟩⟩),
        lt_of_le_of_ne hm.2 (fun e => nb ⟨hx,Or.inl ⟨j,hj,Or.inr e⟩⟩)⟩
    · exact lt_of_le_of_ne hx.2.1 (fun e => nb ⟨hx,Or.inr (Or.inl ⟨l,e.symm⟩)⟩)
    exact lt_of_le_of_ne hx.2.2 (fun e => nb ⟨hx,Or.inr (Or.inr (Or.inl ⟨h,e⟩))⟩)
  obtain ⟨V,W,_,hw,hv,h₀,hg⟩ := generalized_tube_lemma hc isCompact_singleton
    (D.deep_open a b L H) sub
  obtain ⟨s,hs,h⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (h₀ (mem_singleton 0)))
  have e : s/2 ∈ Metric.ball (0:ℝ) s := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hs)]
    exact half_lt_self hs
  exact ⟨s/2,half_pos hs,fun x hx hn =>
    hg (show (x,s/2) ∈ V ×ˢ W from ⟨hv ⟨hx,hn⟩,h e⟩)⟩

private def rise (δ x : ℝ) := Real.smoothTransition (2*x/δ - 1)

private lemma rise_smooth (δ : ℝ) : ContDiff ℝ ∞ (rise δ) := by
  unfold rise
  apply Real.smoothTransition.contDiff.comp
  simp only [div_eq_mul_inv]
  exact ((contDiff_const.mul contDiff_id).mul contDiff_const).sub contDiff_const

private lemma rise_one (hδ : 0 < δ) {y : ℝ} (h : δ < y) : rise δ y = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_sub_iff_add_le,le_div_iff₀ hδ]
  linarith

private lemma rise_zero (hδ : 0 < δ) {y : ℝ} (h : y < δ/2) : rise δ y = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((div_le_one hδ).mpr (by linarith)))

def gate (δ : ℝ) (x : E n) :=
  ∏ j ∈ D.walls, rise δ (x j - D.l j) * rise δ (D.u j - x j)

lemma gate_range (δ : ℝ) (x : E n) : D.gate δ x ∈ Icc (0:ℝ) 1 := by
  have h (j : Fin n) (_ : j ∈ D.walls) :
      0 ≤ rise δ (x j - D.l j) * rise δ (D.u j - x j) :=
    mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
  exact ⟨Finset.prod_nonneg h,Finset.prod_le_one h (fun _ _ =>
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans
      (Real.smoothTransition.le_one _))⟩

lemma gate_smooth (δ : ℝ) : ContDiff ℝ ∞ (D.gate δ) := by
  unfold gate
  induction D.walls using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact contDiff_const
  | @insert j S h ih =>
    simp only [Finset.prod_insert h]
    have hc : ContDiff ℝ ∞ (fun x : E n => x j) := contDiff_piLp_apply 2
    exact (((rise_smooth δ).comp (hc.sub contDiff_const)).mul
      ((rise_smooth δ).comp (contDiff_const.sub hc))).mul ih

lemma gate_deep (hδ : 0 < δ) {x : E n} (hx : D.Deep a b δ L H x) : D.gate δ x = 1 := by
  apply Finset.prod_eq_one
  intro j hj
  have e := hx.1 j hj
  rw [rise_one hδ (show δ < x j - D.l j by linarith [e.1]),
      rise_one hδ (show δ < D.u j - x j by linarith [e.2]),one_mul]

lemma gate_side (hδ : 0 < δ) {x : E n} (hx : D.side x) :
    ∀ᶠ y in 𝓝 x, D.gate δ y = 0 := by
  obtain ⟨j,hj,h⟩ := hx
  have hc : Continuous (fun y : E n => y j) := PiLp.continuous_apply 2 _ _
  rcases h with h|h
  · have hp : x j - D.l j < δ/2 := by rw [h,sub_self]; exact half_pos hδ
    filter_upwards [(hc.sub continuous_const).continuousAt.eventually (gt_mem_nhds hp)] with y hy
    apply Finset.prod_eq_zero hj
    rw [rise_zero hδ (show y j - D.l j < δ/2 from hy),zero_mul]
  have hp : D.u j - x j < δ/2 := by rw [h,sub_self]; exact half_pos hδ
  filter_upwards [(continuous_const.sub hc).continuousAt.eventually (gt_mem_nhds hp)] with y hy
  apply Finset.prod_eq_zero hj
  rw [rise_zero hδ (show D.u j - y j < δ/2 from hy),mul_zero]

lemma gate_eq (δ : ℝ) {x y : E n} (e : ∀ j, j ≠ D.r → x j = y j) :
    D.gate δ x = D.gate δ y := by
  apply Finset.prod_congr rfl
  intro j hj
  rw [e j (fun h => D.free (h ▸ hj))]

end FiniteTransport.Box.Slab
