import FiniteDirect.Order
import FiniteDirect.PlaqueBasic
import FiniteDirect.TransportHomology

/-!
# Restriction of local transports

Each vertex map acts on both endpoints by its affine extension. The
ambient linear extension has the same formula at repeated vertices,
so this preserves local regularity even for degenerate simplices.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Plaque
open Filter
open scoped Topology ContDiff
variable {j m k n : ℕ} {T U : Data n k}

omit [FiniteDirect.Regularity] in
lemma pull_id (T : Data n k) : restrict id T = T := by
  funext a b
  simp only [restrict, stdSimplex.map_id_apply]

omit [FiniteDirect.Regularity] in
lemma pull_comp (v : Fin (m + 1) → Fin (k + 1)) (w : Fin (j + 1) → Fin (m + 1))
    (T : Data n k) : restrict w (restrict v T) = restrict (v ∘ w) T := by
  funext a b
  simp only [restrict, stdSimplex.map_comp_apply]

/-- Pull back the ambient smooth extension along the linear map on
both sets of barycentric coordinates, keeping the spatial variable. -/
lemma regular_pull (v : Fin (m + 1) → Fin (k + 1)) (a b : Δ m) (x : E n)
    (h : Regular T (stdSimplex.map v a) (stdSimplex.map v b) x) :
    Regular (restrict v T) a b x := by
  obtain ⟨V, hV, G, hG, e⟩ := h
  let L : Parameters m →ₗ[ℝ] Parameters k := FunOnFinite.linearMap ℝ ℝ v
  let f : Parameters m × Parameters m × E n → Parameters k × Parameters k × E n :=
    fun p => (L p.1, L p.2.1, p.2.2)
  have hL : ContDiff ℝ FiniteDirect.order L := L.toContinuousLinearMap.contDiff
  have hf : ContDiff ℝ FiniteDirect.order f :=
    (hL.comp contDiff_fst).prodMk ((hL.comp (contDiff_fst.comp contDiff_snd)).prodMk
      (contDiff_snd.comp contDiff_snd))
  refine ⟨f ⁻¹' V, hf.continuous.continuousAt.preimage_mem_nhds hV, G ∘ f,
    hG.comp hf.contDiffOn (Set.mapsTo_preimage f V), ?_⟩
  exact fun s t y hy => e (stdSimplex.map v s) (stdSimplex.map v t) y hy

lemma local_pull (v : Fin (m + 1) → Fin (k + 1)) (h : Local T) :
    Local (restrict v T) := by
  refine ⟨fun _ _ => h.identity _ _, ?_, fun a x => regular_pull v a a x (h.smooth _ x), ?_⟩
  · obtain ⟨R, s⟩ := h.support
    exact ⟨R, fun _ _ _ hx => s _ _ _ hx⟩
  intro a x
  let g : Δ m → Δ k := stdSimplex.map v
  let f : Δ m × Δ m × Δ m × E n → Δ k × Δ k × Δ k × E n :=
    fun p => (g p.1, g p.2.1, g p.2.2.1, p.2.2.2)
  have hg : Continuous g := stdSimplex.continuous_map _
  have hf : Continuous f := by fun_prop
  exact (hf.tendsto (a, a, a, x)).eventually (h.law (g a) x)

omit [FiniteDirect.Regularity] in
lemma agree_pull (v : Fin (m + 1) → Fin (k + 1)) (h : Agree T U) :
    Agree (restrict v T) (restrict v U) := by
  intro a x
  let g : Δ m → Δ k := stdSimplex.map v
  let f : Δ m × Δ m × E n → Δ k × Δ k × E n := fun p => (g p.1, g p.2.1, p.2.2)
  have hg : Continuous g := stdSimplex.continuous_map _
  have hf : Continuous f := by fun_prop
  exact (hf.tendsto (a, a, x)).eventually (h (g a) x)

end FiniteTransport.Plaque
