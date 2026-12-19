import TransportStatement
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Pulling back the raw definition without the plot construction

This file uses only the statement and mathlib. A map of the finite
vertex sets extends linearly on ambient parameter spaces. Pulling back
the local smoothness witness along this map also covers degeneracies.
-/

noncomputable section
namespace SmoothTransport.Test
open CategoryTheory Simplicial
open scoped ContDiff Topology
variable {n k m j : ℕ}

abbrev Label (n k : ℕ) := {T : Data n k // Valid T}

def reindex (v : Fin (m+1) → Fin (k+1)) (T : Data n k) : Data n m :=
  fun a b => T (stdSimplex.map v a) (stdSimplex.map v b)

lemma valid_pull (v : Fin (m+1) → Fin (k+1)) (T : Label n k) :
    Valid (reindex v T.val) := by
  refine ⟨fun a => T.property.identity _, fun a b c => T.property.composition _ _ _,
    ⟨T.property.support.choose,fun a b => T.property.support.choose_spec _ _⟩,?_⟩
  intro a b x
  obtain ⟨U,o,f,s,e⟩ := T.property.smooth (stdSimplex.map v a) (stdSimplex.map v b) x
  let L : Parameters m →L[ℝ] Parameters k := (FunOnFinite.linearMap ℝ ℝ v).toContinuousLinearMap
  let r := fun y : Parameters m × E n => (L y.1,y.2)
  have sm : ContDiff ℝ ∞ r := (L.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have w : r (b.val,x) = ((stdSimplex.map v b).val,x) := rfl
  refine ⟨r ⁻¹' U, sm.continuous.continuousAt.preimage_mem_nhds (w.symm ▸ o),
    f ∘ r, s.comp sm.contDiffOn (fun _ h => h), ?_⟩
  exact fun t y ht => e (stdSimplex.map v t) y ht

def pull (v : Fin (m+1) → Fin (k+1)) (T : Label n k) : Label n m :=
  ⟨reindex v T.val, valid_pull v T⟩

lemma identity (T : Label n k) : pull id T = T := by
  apply Subtype.ext
  funext a b
  change T.val (stdSimplex.map id a) (stdSimplex.map id b) = _
  rw [stdSimplex.map_id_apply,stdSimplex.map_id_apply]

lemma composite (v : Fin (m+1) → Fin (k+1)) (w : Fin (j+1) → Fin (m+1)) (T : Label n k) :
    pull (v ∘ w) T = pull w (pull v T) := by
  apply Subtype.ext
  funext a b
  change _ = T.val (stdSimplex.map v (stdSimplex.map w a)) (stdSimplex.map v (stdSimplex.map w b))
  rw [stdSimplex.map_comp_apply,stdSimplex.map_comp_apply]
  rfl

def model (n : ℕ) : SSet.{0} where
  obj s := Label n s.unop.len
  map f := ↾fun T => pull f.unop.toOrderHom T
  map_id _ := ConcreteCategory.hom_ext _ _ (fun T => identity T)
  map_comp f g := ConcreteCategory.hom_ext _ _ (fun T =>
    composite f.unop.toOrderHom g.unop.toOrderHom T)

lemma face_formula (x : Label n (k+1)) (i : Fin (k+2)) :
    ((model n).δ i x : Label n k).val = face i x.val := rfl

end SmoothTransport.Test
