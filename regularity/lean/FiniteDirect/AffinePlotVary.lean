import FiniteDirect.AffinePlotOpen

/-!
# Families of small displacements and barycentric interpolation
-/

noncomputable section
namespace FiniteOrderTools.AffinePlot
open Rapid Set Filter Topology Metric
open scoped ContDiff

variable {m n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d e : Point n → E → E}

lemma Admits.move {f : Point n → Diff E} (h : Admits f) : Varies (fun t => Rapid.move (f t)) := by
  obtain ⟨F,⟨r,U,ho,hu,hk,hc⟩,he⟩ := h
  refine ⟨fun p => Rapid.move (F p),r,U,ho,hu,fun t => congrArg Rapid.move (he t),?_,?_⟩
  · intro p hp x hx
    exact sub_eq_zero.mpr (hk p hp x hx)
  · exact fun z hz => (hc z hz).sub contDiffAt_snd

lemma Varies.add (a : Varies d) (b : Varies e) : Varies (fun t => d t + e t) := by
  obtain ⟨u,r,U,ho,hU,he,hk,hs⟩ := a
  obtain ⟨v,s,V,hp,hV,hf,hl,ht⟩ := b
  refine ⟨fun p => u p + v p,max r s,U ∩ V,ho.inter hp,subset_inter hU hV,
    fun t => congrArg₂ (· + ·) (he t) (hf t),?_,?_⟩
  · intro p h x hx
    dsimp only
    rw [Pi.add_apply,hk p h.1 _ ((le_max_left _ _).trans_lt hx),
      hl p h.2 _ ((le_max_right _ _).trans_lt hx),zero_add]
  · exact fun z hz => (hs z hz.1).add (ht z hz.2)

lemma Varies.smul (a : Varies d) {c : Param n → ℝ} (hc : ContDiff ℝ ∞ c) :
    Varies (fun t => c t.val • d t) := by
  obtain ⟨u,r,U,ho,hU,he,hk,hs⟩ := a
  refine ⟨fun p => c p • u p,r,U,ho,hU,fun t => congrArg (c t.val • ·) (he t),?_,?_⟩
  · intro p h x hx
    dsimp only
    rw [Pi.smul_apply,hk p h x hx,smul_zero]
  · exact fun z hz => ((hc.comp contDiff_fst).contDiffAt).smul (hs z hz)

lemma Varies.pull (a : Varies d) (v : Fin (m+1) → Point n) :
    Varies (fun t => d (bary v t)) := by
  obtain ⟨u,r,U,ho,hU,he,hk,hs⟩ := a
  refine ⟨u ∘ interpolate v,r,(interpolate v) ⁻¹' U,ho.preimage (interpolate v).continuous,
    fun _ h => hU (interpolate_mem v h),fun t => he (bary v t),fun _ h => hk _ h,?_⟩
  intro z hz
  exact (hs (interpolate v z.1,z.2) hz).comp z
    ((((interpolate v).contDiff.comp contDiff_fst).prodMk contDiff_snd).contDiffAt)

def affineMove (v : Fin (n+1) → Diff E) (t : Point n) : E → E :=
  ∑ i, t.val i • move (v i)

lemma affineMove_formula (v : Fin (n+1) → Diff E) (t : Point n) (x : E) :
    x + affineMove v t x = mix (fun i => v i • x) t.val := by
  have he : affineMove v t x = mix (fun i => v i • x - x) t.val := by
    rw [affineMove,Finset.sum_apply,mix_apply]
    rfl
  rw [he,mix_sub (fun i => v i • x) (fun _ => x),mix_const,add_sub_cancel]

theorem affineMove_varies (v : Fin (n+1) → Diff E) : Varies (affineMove v) := by
  choose R hR using fun i => Rapid.support (v i)
  obtain ⟨r,hr⟩ := Finite.exists_le R
  let u := fun p : Param n => ∑ i, p i • move (v i)
  refine ⟨u,r,univ,isOpen_univ,subset_univ _,fun _ => rfl,?_,?_⟩
  · intro p _ x hx
    rw [show u p = ∑ i, p i • move (v i) from rfl,Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    have h : move (v i) x = 0 := sub_eq_zero.mpr (hR i _ ((hr i).trans_lt hx))
    rw [Pi.smul_apply,h,smul_zero]
  · intro z _
    have h : ContDiff ℝ ∞ (Function.uncurry u) := by
      unfold u Function.uncurry
      simp_rw [Finset.sum_apply,Pi.smul_apply]
      apply ContDiff.sum
      intro i _
      exact ((contDiff_apply ℝ ℝ i).comp contDiff_fst).smul
        ((smooth_move (v i)).comp contDiff_snd)
    exact h.contDiffAt

variable [FiniteDimensional ℝ E]

def SmallVertices (v : Fin (n+1) → Diff E) : Prop :=
  ∀ i, gauge (v i) 1 ≤ 1/4

lemma derivative_of_gauge {g : Diff E} (h : gauge g 1 ≤ 1/4) (x : E) :
    ‖fderiv ℝ (move g) x‖ ≤ 1/4 := by
  simpa only [norm_iteratedFDeriv_one] using ((gauge_size g 1 x) 1 le_rfl).trans h

lemma affineMove_bound {v : Fin (n+1) → Diff E} (hv : SmallVertices v) (t : Point n) (x : E) :
    ‖fderiv ℝ (affineMove v t) x‖ ≤ 1/4 := by
  have hd (i : Fin (n+1)) : DifferentiableAt ℝ (move (v i)) x :=
    (smooth_move _).differentiable (by simp) _
  have h (i) (_ : i ∈ Finset.univ) : DifferentiableAt ℝ (t.val i • move (v i)) x :=
    (hd i).const_smul _
  rw [affineMove,fderiv_sum h]
  apply (norm_sum_le ..).trans
  apply le_trans (b := ∑ i, t.val i * (1/4))
  · apply Finset.sum_le_sum
    intro i _
    rw [fderiv_const_smul (hd i),norm_smul,Real.norm_of_nonneg (positive t i)]
    exact mul_le_mul_of_nonneg_left (derivative_of_gauge (hv i) _) (positive t i)
  · rw [← Finset.sum_mul,weights,one_mul]

theorem affine_family {v : Fin (n+1) → Diff E} (h : SmallVertices v) :
    ∃ f : Point n → Diff E, Admits f ∧
      ∀ t (x : E), f t • x = mix (fun i => v i • x) t.val := by
  obtain ⟨f,hf,he⟩ := (affineMove_varies v).realize (affineMove_bound h)
  exact ⟨f,hf,fun t x => (he t x).trans (affineMove_formula _ _ _)⟩

end FiniteOrderTools.AffinePlot
