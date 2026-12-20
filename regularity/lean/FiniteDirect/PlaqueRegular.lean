import FiniteDirect.Order
import FiniteDirect.PlaqueBasic

/-!
# Regularity of transport from diagonal data

Use both diagonal extensions, with the fixed spatial map T a b between
them. All three factors have the same finite order.
-/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Plaque
open Filter
open scoped Topology ContDiff

variable {k n : ℕ} {T : Data n k}

lemma valid_of_diagonal (idT : ∀ a x, T a a x = x)
    (compT : ∀ a b c x, T b c (T a b x) = T a c x)
    (supT : Supported T) (diag : ∀ a x, Regular T a a x)
    (space : ∀ a b, ContDiff ℝ FiniteDirect.order (T a b)) : Valid T := by
  refine ⟨idT,compT,supT,?_⟩
  intro a b x
  obtain ⟨U,hU,F,hF,eF⟩ := diag a x
  obtain ⟨V,hV,G,hG,eG⟩ := diag b (T a b x)
  let i : Parameters k × Parameters k × E n → Parameters k × Parameters k × E n :=
    fun p => (p.1,a.val,p.2.2)
  have hi : ContDiff ℝ FiniteDirect.order i :=
    contDiff_fst.prodMk (contDiff_const.prodMk (contDiff_snd.comp contDiff_snd))
  have hu : i ⁻¹' U ∈ 𝓝 (a.val,b.val,x) :=
    hi.continuous.continuousAt.preimage_mem_nhds hU
  have hf := hF.comp hi.contDiffOn (Set.mapsTo_preimage i U)
  let j : Parameters k × Parameters k × E n → Parameters k × Parameters k × E n :=
    fun p => (b.val,p.2.1,T a b (F (i p)))
  have hj : ContDiffOn ℝ FiniteDirect.order j (i ⁻¹' U) :=
    contDiffOn_const.prodMk ((contDiff_fst.comp contDiff_snd).contDiffOn.prodMk
      ((space a b).comp_contDiffOn hf))
  have he : j (a.val,b.val,x) = (b.val,b.val,T a b x) := by
    change (b.val,b.val,T a b (F (a.val,a.val,x))) = _
    rw [eF a a x (mem_of_mem_nhds hU),idT]
  have hv : j ⁻¹' V ∈ 𝓝 (a.val,b.val,x) :=
    (hj.continuousOn.continuousAt hu).preimage_mem_nhds (by rw [he]; exact hV)
  refine ⟨_,inter_mem hu hv,G ∘ j,hG.comp (hj.mono Set.inter_subset_left)
    (fun _ h => h.2),?_⟩
  intro s t y h
  refine (eG b t (T a b (F (s.val,a.val,y))) h.2).trans ?_
  rw [eF s a y h.1,compT,compT]

lemma valid_regular (h : Valid T) (a b : Δ k) (x : E n) : Regular T a b x :=
  h.smooth a b x

lemma valid_local (h : Valid T) : Local T where
  identity := h.identity
  support := h.support
  smooth a x := valid_regular h a a x
  law _ _ := Eventually.of_forall fun p => h.composition p.1 p.2.1 p.2.2.1 p.2.2.2

end FiniteTransport.Plaque
