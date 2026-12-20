import FiniteDirect.AffinePlotModel

/-!
# A uniform open neighborhood of a small family

The derivative in the spatial variables is jointly continuous. A tube
argument around the compact parameter simplex times a support ball
produces an open neighborhood on which every slice is a perturbation.
-/

noncomputable section
namespace FiniteOrderTools.AffinePlot
open Rapid Set Filter Topology Metric
open scoped ContDiff NNReal

variable {P E Y : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}

lemma spatial_smooth {u : P → E → Y} {z : P × E}
    (h : ContDiffAt ℝ ∞ (Function.uncurry u) z) :
    ContDiffAt ℝ ∞ (fun w : P × E => fderiv ℝ (u w.1) w.2) z := by
  let v := fun (w : P × E) (x : E) => u w.1 x
  have hc : ContDiffAt ℝ ∞ (Function.uncurry v) (z,z.2) :=
    h.comp (z,z.2) (((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffAt)
  exact hc.fderiv contDiffAt_snd (by simp)

lemma slice_smooth {u : P → E → Y} {p : P}
    (h : ∀ x, ContDiffAt ℝ ∞ (Function.uncurry u) (p,x)) : ContDiff ℝ ∞ (u p) := by
  rw [contDiff_iff_contDiffAt]
  exact fun x => (h x).comp x (contDiffAt_const.prodMk contDiffAt_id)

lemma single_shift [FiniteDimensional ℝ E] {u : E → E} (hu : ContDiff ℝ ∞ u)
    {r : ℝ} (hk : ∀ x, r < ‖x‖ → u x = 0)
    (hb : ∀ x, ‖fderiv ℝ u x‖ ≤ 1/2) :
    ∃ g : Diff E, Inside g.val r ∧ ∀ x, g • x = x + u x := by
  rcases subsingleton_or_nontrivial E with h|h
  · exact ⟨1,fun _ _ => rfl,fun _ => h.elim _ _⟩
  let K : ℝ≥0 := ⟨1/2,by norm_num⟩
  have hK : K < 1 := by rw [← NNReal.coe_lt_coe]; change (1:ℝ)/2 < 1; norm_num
  obtain ⟨A,ha,hf,hi⟩ := Factor.perturbation hu hK (fun x => (NNReal.coe_le_coe).mp (hb x))
  have hs : Inside A.toEquiv r := by
    intro x hx
    change A x = x
    rw [ha,hk x hx,add_zero]
  exact ⟨⟨A.toEquiv,hf,hi,r,hs⟩,hs,ha⟩

def Varies (d : Point n → E → E) : Prop :=
  ∃ (u : Param n → E → E) (r : ℝ) (U : Set (Param n)),
    IsOpen U ∧ domain n ⊆ U ∧ (∀ t : Point n, u t.val = d t) ∧
    (∀ p ∈ U, ∀ x, r < ‖x‖ → u p x = 0) ∧
    ∀ z : Param n × E, z.1 ∈ U → ContDiffAt ℝ ∞ (Function.uncurry u) z

lemma Varies.smooth {d : Point n → E → E} (h : Varies d) (t : Point n) :
    ContDiff ℝ ∞ (d t) := by
  obtain ⟨u,_,_,_,hu,he,_,hs⟩ := h
  rw [← he]
  exact slice_smooth (fun x => hs (t.val,x) (hu t.property))

lemma small_neighborhood [FiniteDimensional ℝ E] {u : P → E → E} {r : ℝ} {U S : Set P}
    (ho : IsOpen U) (hc : IsCompact S) (hS : S ⊆ U)
    (hk : ∀ p ∈ U, ∀ x, r < ‖x‖ → u p x = 0)
    (hs : ∀ z : P × E, z.1 ∈ U → ContDiffAt ℝ ∞ (Function.uncurry u) z)
    (hb : ∀ p ∈ S, ∀ x, ‖fderiv ℝ (u p) x‖ ≤ 1/4) :
    ∃ W : Set P, IsOpen W ∧ S ⊆ W ∧ W ⊆ U ∧
      ∀ p ∈ W, ∀ x, ‖fderiv ℝ (u p) x‖ ≤ 1/2 := by
  let G := {z : P × E | z.1 ∈ U ∧ ‖fderiv ℝ (u z.1) z.2‖ < 1/2}
  have hG : IsOpen G := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hz' := (spatial_smooth (hs z hz.1)).continuousAt.norm
    exact inter_mem (continuous_fst.continuousAt (ho.mem_nhds hz.1))
      (hz' (gt_mem_nhds hz.2))
  have hi : S ×ˢ closedBall (0:E) r ⊆ G :=
    fun z hz => ⟨hS hz.1,(hb _ hz.1 z.2).trans_lt (by norm_num)⟩
  obtain ⟨W,V,hw,_,h₁,h₂,h₃⟩ := generalized_tube_lemma hc (isCompact_closedBall ..) hG hi
  refine ⟨W ∩ U,hw.inter ho,subset_inter h₁ hS,inter_subset_right,?_⟩
  intro p hp x
  by_cases h : x ∈ closedBall (0:E) r
  · exact (h₃ (show (p,x) ∈ W ×ˢ V from ⟨hp.1,h₂ h⟩)).2.le
  have he : u p =ᶠ[𝓝 x] 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds h] with y hy
    exact hk p hp.2 y (by simpa [mem_closedBall_zero_iff] using hy)
  rw [he.fderiv_eq,fderiv_zero,Pi.zero_apply,norm_zero]
  norm_num

theorem Varies.realize [FiniteDimensional ℝ E] {d : Point n → E → E} (h : Varies d)
    (hb : ∀ t x, ‖fderiv ℝ (d t) x‖ ≤ 1/4) :
    ∃ f : Point n → Diff E, Admits f ∧ ∀ t x, f t • x = x + d t x := by
  classical
  obtain ⟨u,r,U,ho,hU,he,hk,hs⟩ := h
  have h₀ (p : Param n) (hp : p ∈ domain n) (x : E) :
      ‖fderiv ℝ (u p) x‖ ≤ 1/4 := by
    rw [he ⟨p,hp⟩]
    exact hb _ _
  obtain ⟨W,hw,hW,hu,hbound⟩ := small_neighborhood ho (compact n) hU hk hs h₀
  have ht (p : Param n) : ∃ g : Diff E, p ∈ W → Inside g.val r ∧ ∀ x, g • x = x + u p x := by
    by_cases hp : p ∈ W
    · obtain ⟨g,hg,hx⟩ := single_shift (slice_smooth (u:=u) (p:=p)
        (fun x => hs (p,x) (hu hp))) (hk p (hu hp)) (hbound p hp)
      exact ⟨g,fun _ => ⟨hg,hx⟩⟩
    · exact ⟨1,fun e => (hp e).elim⟩
  choose F hF using ht
  have hreg : Regular (domain n) F := by
    refine ⟨r,W,hw,hW,fun p hp => (hF p hp).1,?_⟩
    intro z hz
    apply (contDiffAt_snd.add (hs z (hu hz))).congr_of_eventuallyEq
    filter_upwards [continuous_fst.continuousAt (x:=z) (hw.mem_nhds hz)] with w h
    exact (hF _ h).2 w.2
  refine ⟨fun t => F t.val,⟨F,hreg,fun _ => rfl⟩,?_⟩
  intro t x
  rw [← he t]
  exact (hF _ (hW t.property)).2 x

end FiniteOrderTools.AffinePlot
