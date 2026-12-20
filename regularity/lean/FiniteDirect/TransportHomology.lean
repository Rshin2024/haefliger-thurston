import FiniteDirect.TransportStatement
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.AlgebraicTopology.SimplicialSet.Basic

/-!
# Finite-order transports as a simplicial set

Both endpoints are pulled back by the same affine map. The ambient
linear extension preserves the given joint finite regularity, including
on degenerate faces of the closed simplex.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport
open scoped ContDiff Topology Classical
open Filter CategoryTheory Simplicial

variable {n k j m : ℕ}

abbrev Simplex (n k : ℕ) := {T : Data n k // Valid T}

def restrict (v : Fin (m+1) → Fin (k+1)) (T : Data n k) : Data n m :=
  fun a b => T (stdSimplex.map v a) (stdSimplex.map v b)

theorem Valid.restrict {T : Data n k} (h : Valid T) (v : Fin (m+1) → Fin (k+1)) :
    Valid (FiniteTransport.restrict v T) := by
  refine ⟨fun a x => h.identity _ _, fun a b c x => h.composition _ _ _ _, ?_, ?_⟩
  · obtain ⟨R, hR⟩ := h.support
    exact ⟨R, fun _ _ _ hx => hR _ _ _ hx⟩
  intro a b x
  obtain ⟨V,hV,G,hG,e⟩ := h.smooth (stdSimplex.map v a) (stdSimplex.map v b) x
  let L : Parameters m →L[ℝ] Parameters k :=
    (FunOnFinite.linearMap ℝ ℝ v).toContinuousLinearMap
  let F := fun q : Parameters m × Parameters m × E n => (L q.1, L q.2.1, q.2.2)
  have hF : ContDiff ℝ FiniteDirect.order F :=
    (L.contDiff.comp contDiff_fst).prodMk
      ((L.contDiff.comp contDiff_snd.fst).prodMk contDiff_snd.snd)
  refine ⟨F ⁻¹' V, hF.continuous.continuousAt.preimage_mem_nhds hV,
    G ∘ F, hG.comp hF.contDiffOn (fun _ hu => hu), ?_⟩
  exact fun s t y hy => e (stdSimplex.map v s) (stdSimplex.map v t) y hy

def take (v : Fin (m+1) → Fin (k+1)) (T : Simplex n k) : Simplex n m :=
  ⟨restrict v T.val, T.property.restrict v⟩

lemma identity (T : Simplex n k) : take id T = T := by
  apply Subtype.ext
  funext a b
  change T.val (stdSimplex.map id a) (stdSimplex.map id b) = _
  rw [stdSimplex.map_id_apply,stdSimplex.map_id_apply]

lemma composite (v : Fin (m+1) → Fin (k+1)) (w : Fin (j+1) → Fin (m+1)) (T : Simplex n k) :
    take (v ∘ w) T = take w (take v T) := by
  apply Subtype.ext
  funext a b
  change _ = T.val (stdSimplex.map v (stdSimplex.map w a)) (stdSimplex.map v (stdSimplex.map w b))
  rw [stdSimplex.map_comp_apply,stdSimplex.map_comp_apply]
  rfl

def simplicial (n : ℕ) : SSet.{0} where
  obj s := Simplex n s.unop.len
  map f := ↾fun T => take f.unop.toOrderHom T
  map_id s := ConcreteCategory.hom_ext _ _ (fun T => identity T)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro T
    exact composite f.unop.toOrderHom g.unop.toOrderHom T

end FiniteTransport
