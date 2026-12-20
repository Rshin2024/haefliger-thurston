import FiniteDirect.AffinePlotStairChain
import FiniteDirect.AffinePlotPrism

/-!
# The ordered straight homotopy in every degree

The old and new simplices have the same vertices. On a face the
chosen representatives may differ by constant right translation.
The equality for the side of the prism holds in based plots.
-/

noncomputable section
namespace FiniteOrderTools.AffinePlot.Stairs
open Refinement.Tuples Finsupp Prism

variable {X Y Z : Type} {n m p : ℕ}

def ordered (n : ℕ) : Raw (Fin (n+1)) := word (List.ofFn id)

lemma ordered_boundary (n : ℕ) :
    boundary _ (ordered (n+1)) = ∑ i : Fin (n+2), (-1:ℤ)^i.val •
      reindex i.succAbove (ordered n) := by
  simp only [ordered,boundary_word,vector_faces,reindex_word,List.map_ofFn,id_eq,Function.comp_id]

lemma prism_change {U : Type} (f g : X → Y) (f' g' : Z → U) (j : X → Z) (r : Y → U)
    (a : ∀ i, r (f i) = f' (j i)) (b : ∀ i, r (g i) = g' (j i)) (l : List X) :
    reindex r (prismWords f g l) = prismWords f' g' (l.map j) := by
  induction l with
  | nil => simp [prismWords]
  | cons x xs ih =>
    have e : r ∘ g = g' ∘ j := funext b
    rw [prismWords,reindex_prepend,map_sub,reindex_word,List.map_map,e,ih,List.map_cons (f:=j),
      prismWords,a,← List.map_map, List.map_cons (f:=j)]

def slab (n : ℕ) : Raw (Mark n) := prismRaw low high (ordered n)

lemma side_slab (i : Fin (n+2)) :
    prismRaw low high (reindex i.succAbove (ordered n)) = reindex (liftFace i) (slab n) := by
  rw [slab,ordered,reindex_word,prism_word,prism_word]
  exact (prism_change low high low high i.succAbove (liftFace i) (lift_low i) (lift_high i) _).symm

lemma slab_boundary (n : ℕ) :
    boundary _ (slab (n+1)) + ∑ i : Fin (n+2), (-1:ℤ)^i.val •
      reindex (liftFace i) (slab n) =
      word (List.ofFn high) - word (List.ofFn low) := by
  have h := prism_homotopy_raw low high (ordered (n+1))
  rw [ordered_boundary] at h
  simp only [map_sum,map_zsmul,side_slab] at h
  change boundary _ (slab (n+1)) + _ = reindex high (ordered (n+1)) -
    reindex low (ordered (n+1)) at h
  rwa [ordered,reindex_word,reindex_word,List.map_ofFn,List.map_ofFn,Function.comp_id,
    Function.comp_id] at h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def bandDraw (σ : Plot E n) (p : ℕ) : Raw (Mark n) →+ Chain E p :=
  render (fun v => atom (sweep σ v))

lemma bandDraw_boundary {σ : Plot E n} (h : Thin σ) (p : ℕ) (z : Raw (Mark n)) :
    differential p (bandDraw σ (p+1) z) = bandDraw σ p (boundary _ z) := by
  apply render_boundary (fun v => atom (sweep σ v)) (fun v => atom (sweep σ v))
    (differential p).toAddMonoidHom _ z
  intro v
  simp only [LinearMap.toAddMonoidHom_coe,differential_atom,sweep_face h]

lemma bandDraw_side {σ : Plot E (n+1)} (h : Thin σ) (i : Fin (n+2)) (p : ℕ)
    (z : Raw (Mark n)) :
    bandDraw σ p (reindex (liftFace i) z) = bandDraw (σ.face i) p z := by
  rw [bandDraw,bandDraw,render_map]
  simp only [sweep_side h]

def vertices (σ : Plot E n) := fun i => σ.val (corner i)

def straight (n : ℕ) : Chain E n →ₗ[ℤ] Chain E n :=
  linearCombination ℤ (fun σ => atom (affine (vertices σ)))

def traceStraight (n : ℕ) : Chain E n →ₗ[ℤ] Chain E (n+1) :=
  linearCombination ℤ (fun σ => bandDraw σ (n+1) (slab n))

lemma straight_atom (σ : Plot E n) :
    straight n (atom σ) = atom (affine (vertices σ)) := by
  rw [straight,atom,linearCombination_single,one_smul]

lemma traceStraight_atom (σ : Plot E n) :
    traceStraight n (atom σ) = bandDraw σ (n+1) (slab n) := by
  rw [traceStraight,atom,linearCombination_single,one_smul]

lemma bandDraw_high {σ : Plot E n} (h : Thin σ) :
    bandDraw σ n (word (List.ofFn high)) = straight n (atom σ) := by
  rw [bandDraw,render_vector,sweep_high h,straight_atom]
  rfl

lemma bandDraw_low {σ : Plot E n} (h : Thin σ) :
    bandDraw σ n (word (List.ofFn low)) = atom σ := by
  rw [bandDraw,render_vector,sweep_low h]

lemma traceStraight_boundary_atom {σ : Plot E (n+1)} (h : Thin σ) :
    differential (n+1) (traceStraight (n+1) (atom σ)) + traceStraight n (differential n (atom σ)) =
      straight (n+1) (atom σ) - atom σ := by
  have e := congrArg (bandDraw σ (n+1)) (slab_boundary n)
  rw [map_add,map_sub,bandDraw_high h,bandDraw_low h] at e
  rw [traceStraight_atom,bandDraw_boundary h,← e,add_right_inj,differential_atom]
  simp only [map_sum,map_zsmul,bandDraw_side h,traceStraight_atom]

theorem traceStraight_boundary (v : Chain E (n+1)) (h : ∀ σ ∈ v.support, Thin σ) :
    differential (n+1) (traceStraight (n+1) v) + traceStraight n (differential n v) =
      straight (n+1) v - v := by
  have e := on_support ((differential (n+1)).comp (traceStraight (n+1)) +
    (traceStraight n).comp (differential n)) (straight (n+1) - LinearMap.id) v
  simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply] at e
  exact e (fun σ hσ => traceStraight_boundary_atom (h σ hσ))

end FiniteOrderTools.AffinePlot.Stairs
