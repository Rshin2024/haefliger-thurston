import PlaqueBasic
import TransportTestJoint

/-!
# Regularity of transport from diagonal data

To vary the target near b, first use the fixed spatial map from a to b.
The remaining motion has an ambient extension near the diagonal at b.
Conversely a valid transport has one smooth extension in both endpoints.
-/

noncomputable section
namespace SmoothTransport.Plaque
open Filter
open scoped Topology ContDiff

variable {k n : ℕ} {T : Data n k}

lemma valid_of_diagonal (idT : ∀ a x, T a a x = x)
    (compT : ∀ a b c x, T b c (T a b x) = T a c x)
    (supT : Supported T) (diag : ∀ a x, Regular T a a x)
    (space : ∀ a b, ContDiff ℝ ∞ (T a b)) : Valid T := by
  refine ⟨idT,compT,supT,?_⟩
  intro a b x
  obtain ⟨V,hV,G,hG,eq⟩ := diag b (T a b x)
  let j : Parameters k × E n → Parameters k × Parameters k × E n :=
    fun p => (b.val,p.1,T a b p.2)
  have hj : ContDiff ℝ ∞ j :=
    contDiff_const.prodMk (contDiff_fst.prodMk ((space a b).comp contDiff_snd))
  refine ⟨j ⁻¹' V,hj.continuous.continuousAt.preimage_mem_nhds hV,
    G ∘ j,hG.comp hj.contDiffOn (Set.mapsTo_preimage j V),?_⟩
  intro t y h
  exact (eq b t (T a b y) h).trans (compT a b t y)

lemma valid_regular (h : Valid T) (a b : Δ k) (x : E n) : Regular T a b x := by
  obtain ⟨U,_,G,ho,hu,hg,e,_⟩ := Test.joint_of_valid h
  exact ⟨U ×ˢ U ×ˢ Set.univ,(ho.prod (ho.prod isOpen_univ)).mem_nhds
    ⟨hu a,hu b,trivial⟩,G,hg,fun s t y _ => e s t y⟩

lemma valid_local (h : Valid T) : Local T where
  identity := h.identity
  support := h.support
  smooth a x := valid_regular h a a x
  law _ _ := Eventually.of_forall fun p => h.composition p.1 p.2.1 p.2.2.1 p.2.2.2

end SmoothTransport.Plaque
