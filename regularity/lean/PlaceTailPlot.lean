import PlaceFinite

/-!
# Packing one simultaneous parameter simplex on a common tail

The support radius in the auxiliary realization may be larger than
the given one. The graph identity equates the two realizations on the
closed simplex. One finite exceptional set works for every parameter.
-/

noncomputable section
namespace HaefligerThurston.Placement.Plan
open Rapid AffinePlot Set Metric Filter Real Assembly
open ThinArray (Weight Witness Simplex PlotOver Joint Vertical Covers)

variable {I S D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {B : Plan I S} {a : Weight I} {w : Witness a}
  {n : ℕ} {K : ℝ}

structure Suitable (B : Plan I S) (a : Weight I) : Prop where
  weight : B.A = a.val
  positive : ∀ i, 0 < B.radius i
  clearance : Rates.Cost B.A (fun i => 1/B.radius i)

lemma Suitable.fit_eventual (h : B.Suitable a) (w : Witness a) {R : ℝ} (hr : 0 ≤ R) :
    ∀ᶠ i in cofinite, exp (-w.val i)*R ≤ B.radius i := by
  have he : Rates.Rapid B.A (fun i => exp (-w.val i)*R) := by
    rw [h.weight]
    exact w.faster.rapid hr (fun _ => (mul_comm _ _).le)
  have hp : Rates.Proper B.A := h.weight.symm ▸ a.proper
  exact (he.fits hp (fun _ => by positivity) h.positive h.clearance).mono (fun _ e => e.le)

lemma Suitable.weaken (h : B.Suitable a) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : I → Diff E} (hx : Both w.val x) : Both B.A x := by
  rw [h.weight]
  exact ⟨weaker hx.1 w.faster.eventually_le,weaker hx.2 w.faster.eventually_le⟩

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

theorem tail_plot (hB : B.Suitable a) (hK : 1 ≤ K)
    (p : Point n → B.source D P K) {x : I → Plot (Space D P) n}
    (hx : PlotOver w x) (ep : ∀ t i, (p t).val i = (x i).val t) :
    ∃ (q : S → Param n → Diff (Space D P)) (V : Set I), Joint B.L q ∧ V ∈ cofinite ∧
      ∀ t : Point n, B.gather hK (B.select (p t) V) = fun s => q s t.val := by
  obtain ⟨R,G,hr,hG,hg,he⟩ := hx.global
  let V := {i : I | exp (-w.val i)*R ≤ B.radius i ∧
    ∀ t : Point n, ∀ z : Space D P, G i • (t.val,z) = (t.val,(x i).val t • z)}
  have hv : V ∈ cofinite := (hB.fit_eventual w hr).and he
  let J := ThinArray.cut V G
  have hj : Both B.A J := by
    have e := hB.weaken hG
    exact ⟨ThinArray.decay_cut V e.1,by
      unfold J
      rw [ThinArray.cut_inv]
      exact ThinArray.decay_cut V e.2⟩
  have vert (i) : Vertical (J i) := by
    unfold J
    by_cases hi : i ∈ V
    · rw [ThinArray.cut_mem _ hi];exact (hg i).1
    · rw [ThinArray.cut_out _ hi];exact fun _ => rfl
  let M := max R 2
  have hm : 1 ≤ M := (by norm_num : (1:ℝ) ≤ 2).trans (le_max_right ..)
  have hfix (i) : Fixes (closedBall 0 M ×ˢ window D P M (B.radius i)) (J i) := by
    unfold J
    by_cases hi : i ∈ V
    · rw [ThinArray.cut_mem _ hi]
      exact ThinArray.fixes_le (hg i).2 (Set.prod_mono
        (closedBall_subset_closedBall (le_max_right ..))
        (Set.prod_mono (closedBall_subset_closedBall hi.1)
          (closedBall_subset_closedBall (le_max_left ..))))
    · rw [ThinArray.cut_out _ hi]
      exact fun _ _ => rfl
  obtain ⟨q,hq,hq'⟩ := gather_joint (B:=B) hm hj (fun i => (vert i).covers) hfix
  refine ⟨q,V,hq,hv,?_⟩
  intro t
  have e : (B.select (p t) V).val = fun i => (vert i).slice t.val := by
    funext i
    apply FaithfulSMul.eq_of_smul_eq_smul (α:=Space D P)
    intro z
    have hm := (vert i).covers t.val z
    have hs : (J i) • (t.val,z) = (t.val,(B.select (p t) V).val i • z) := by
      change ThinArray.cut V G i • (t.val,z) = (t.val,ThinArray.cut V (p t).val i • z)
      by_cases hi : i ∈ V
      · rw [ThinArray.cut_mem _ hi,ThinArray.cut_mem _ hi,ep]
        exact hi.2 _ _
      · rw [ThinArray.cut_out _ hi,ThinArray.cut_out _ hi,one_smul,one_smul]
    exact congrArg Prod.snd (hs.symm.trans hm)
  apply (gather_graph hK _).unique
  rw [e]
  exact hq' _

end HaefligerThurston.Placement.Plan
