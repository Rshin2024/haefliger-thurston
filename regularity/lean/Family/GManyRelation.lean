import Disproof.GMany

/-! Lift independent cycles along a generator assignment reflecting finite relations. -/
noncomputable section
namespace HTFamily.G
open FiniteOrderTools.Strip

theorem lift_many {X Y : FiniteOrderTools.Strip.Obj} {k : ℕ}
    (h : HTNegative.Reverse.ManyCycles X k)
    (F : X.simplex (k+1) → Y.Ch (k+1)) (hf : ∀ x, Y.d k (F x) = 0)
    (e : ∀ (ι : Type) [Fintype ι] (x : ι → X.simplex (k+1)) (a : ι → ℤ),
      (∃ w, Y.d (k+1) w = ∑ i, a i • F (x i)) →
      X.d k (∑ i, a i • X.gen (x i)) = 0 →
      ∃ w, X.d (k+1) w = ∑ i, a i • X.gen (x i)) :
    HTNegative.Reverse.ManyCycles Y k := by
  classical
  let L : X.Ch (k+1) →ₗ[ℤ] Y.Ch (k+1) := Finsupp.linearCombination ℤ F
  have gen (x : X.simplex (k+1)) : L (X.gen x) = F x := by
    simp only [L, Obj.gen, Finsupp.linearCombination_single, one_smul]
  have closed (u : X.Ch (k+1)) : Y.d k (L u) = 0 := by
    rw [Obj.expand u]
    simp only [map_sum, map_zsmul, gen, hf, smul_zero, Finset.sum_const_zero]
  have reflect (u : X.Ch (k+1)) (hu : X.d k u = 0)
      (w : Y.Ch (k+2)) (hw : Y.d (k+1) w = L u) :
      ∃ v, X.d (k+1) v = u := by
    have expansion : (∑ i : ↥u.support, u i.val • X.gen i.val) = u := by
      rw [← Finset.attach_eq_univ]
      exact (Finset.sum_attach u.support (fun i => u i • X.gen i)).trans (Obj.expand u).symm
    have image := congrArg L expansion
    simp only [map_sum, map_zsmul, gen] at image
    obtain ⟨v,hv⟩ := e (↥u.support) Subtype.val (fun i => u i.val)
      ⟨w,hw.trans image.symm⟩ (by rw [expansion,hu])
    exact ⟨v,hv.trans expansion⟩
  obtain ⟨z,hz,hn⟩ := h
  refine ⟨fun b => L (z b), fun b => closed (z b), ?_⟩
  intro l t ht a i hi w hw
  obtain ⟨v,hv⟩ := reflect (∑ j, a j • z (t j))
    (by simp only [map_sum, map_zsmul, hz, smul_zero, Finset.sum_const_zero])
    w (by simpa only [map_sum, map_zsmul] using hw)
  exact hn l t ht a i hi v hv

end HTFamily.G
