import Family.GBase

/-! Affine transport commutes with simplex maps and forgets common right factors. -/
noncomputable section
namespace HTFamily.G
variable {d : ℕ}

theorem Affine.pull {j k : ℕ} {w : Fin (k+1) → D d} {t : J d k} (h : Affine w t)
    (v : Fin (j+1) → Fin (k+1)) :
    Affine (w ∘ v) (@FiniteTransport.take (reg d) (2*d) k j v t) := by
  obtain ⟨p, ht, hp⟩ := h
  refine ⟨fun s => p (stdSimplex.map v s), congrArg (FiniteTransport.restrict v) ht, ?_⟩
  intro s x
  rw [hp]
  change (∑ i, (FunOnFinite.linearMap ℝ ℝ v s.val) i • w i x) = _
  simp only [FunOnFinite.linearMap_apply_apply, Finset.sum_smul]
  rw [← Finset.sum_fiberwise Finset.univ v (fun i => s.val i • (w ∘ v) i x)]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Function.comp_apply, (Finset.mem_filter.mp hi).2]

theorem Affine.eq_of_right {k : ℕ} {w v : Fin (k+1) → D d} {t u : J d k}
    (h : Affine w t) (e : Affine v u) (a : D d) (hva : ∀ i, w i = v i * a) :
    t = u := by
  obtain ⟨p, ht, hp⟩ := h
  obtain ⟨q, hu, hq⟩ := e
  have he (s) : p s = q s * a := by
    apply Equiv.ext
    intro x
    rw [hp, Equiv.Perm.mul_apply, hq]
    simp only [hva, Equiv.Perm.mul_apply]
  apply Subtype.ext
  rw [ht, hu]
  funext s b x
  change (p b * (p s)⁻¹) x = (q b * (q s)⁻¹) x
  rw [he b, he s, mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]

theorem Affine.ratio_eq {k : ℕ} {w : Fin (k+1) → D d} {t : J d k} (h : Affine w t)
    (i j : Fin (k+1)) : ratio (forget t) i j = w i * (w j)⁻¹ := by
  let _ := reg d
  obtain ⟨p, ht, hp⟩ := h
  have hv (l : Fin (k+1)) : p (vert l) = w l := by
    apply Equiv.ext
    intro x
    rw [hp]
    simp [Pi.single_apply]
  apply Equiv.ext
  intro x
  change t.val (vert 0) (vert i) (t.val (vert j) (vert 0) x) = _
  rw [t.property.composition, ht, FiniteTransport.ofFamily_apply, hv, hv]
  rfl

end HTFamily.G
