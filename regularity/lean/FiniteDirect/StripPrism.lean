import FiniteDirect.StripMovie
import FiniteDirect.AffinePlotOrderedPrism

/-!
# Signed prism on a finite set of top simplices

The triangulation lives in raw ordered lists. The two face hypotheses
apply only to the original simplices occurring in the given chain.
-/
noncomputable section
namespace FiniteOrderTools.Strip.Movie
open Finsupp Refinement.Tuples AffinePlot.Stairs

variable {X Y : Obj} {k m : ℕ}

def line (b : Bool) (i : V k) : V k × Bool := (i,b)

def band (k : ℕ) : Raw (V k × Bool) :=
  prismRaw (line false) (line true) (ordered k)

lemma band_side (i : Fin (k+2)) :
    prismRaw (line false) (line true) (reindex i.succAbove (ordered k)) =
      reindex (sideMap i) (band k) := by
  rw [band,ordered,reindex_word,prism_word,prism_word]
  exact (prism_change (line false) (line true) (line false) (line true)
    i.succAbove (sideMap i) (fun _ => rfl) (fun _ => rfl) _).symm

lemma band_boundary (k : ℕ) :
    Refinement.Tuples.boundary _ (band (k+1)) +
      ∑ i : Fin (k+2), (-1:ℤ)^i.val • reindex (sideMap i) (band k) =
      word (List.ofFn (line (k:=k+1) true)) - word (List.ofFn (line false)) := by
  have h := prism_homotopy_raw (line false) (line true) (ordered (k+1))
  rw [ordered_boundary] at h
  simp only [map_sum,map_zsmul,band_side] at h
  change Refinement.Tuples.boundary _ (band (k+1)) + _ =
    reindex (line true) (ordered (k+1)) - reindex (line false) (ordered (k+1)) at h
  rwa [ordered,reindex_word,reindex_word,List.map_ofFn,List.map_ofFn,
    Function.comp_id,Function.comp_id] at h

variable (H : Movie X Y)

def evaluate (x : X.simplex k) (m : ℕ) : Raw (V k × Bool) →+ Y.Ch m :=
  render (fun v => Y.gen (H.run x v))

lemma evaluate_end (x : X.simplex k) (b : Bool) :
    H.evaluate x k (word (List.ofFn (line b))) = H.send b k (X.gen x) := by
  rw [evaluate,render_vector,send_gen]
  rfl

lemma evaluate_face {x : X.simplex k} (h : H.ok x) (m : ℕ) (z : Raw (V k × Bool)) :
    Y.d m (H.evaluate x (m+1) z) =
      H.evaluate x m (Refinement.Tuples.boundary _ z) := by
  apply render_boundary (fun v => Y.gen (H.run x v)) (fun v => Y.gen (H.run x v))
    (Y.d m).toAddMonoidHom _ z
  intro v
  simp only [LinearMap.toAddMonoidHom_coe,Obj.d_gen,H.face h,Function.comp_def]

lemma evaluate_side {x : X.simplex (k+1)} (h : H.ok x) (i : Fin (k+2))
    (m : ℕ) (z : Raw (V k × Bool)) :
    H.evaluate x m (reindex (sideMap i) z) = H.evaluate (X.face i x) m z := by
  rw [evaluate,evaluate,render_map]
  simp only [H.side h]

def prism (k : ℕ) : X.Ch k →ₗ[ℤ] Y.Ch (k+1) :=
  linearCombination ℤ fun x => H.evaluate x (k+1) (band k)

lemma prism_gen (x : X.simplex k) :
    H.prism k (X.gen x) = H.evaluate x (k+1) (band k) := by
  rw [prism,Obj.gen,linearCombination_single,one_smul]

lemma boundary_gen {x : X.simplex (k+1)} (h : H.ok x) :
    Y.d (k+1) (H.prism (k+1) (X.gen x)) + H.prism k (X.d k (X.gen x)) =
      H.send true (k+1) (X.gen x) - H.send false (k+1) (X.gen x) := by
  have e := congrArg (H.evaluate x (k+1)) (band_boundary k)
  rw [map_add,map_sub,evaluate_end,evaluate_end] at e
  rw [prism_gen,evaluate_face _ h,←e,add_right_inj,Obj.d_gen]
  simp only [map_sum,map_zsmul,evaluate_side _ h,prism_gen]

theorem boundary (z : X.Ch (k+1)) (h : ∀ x ∈ z.support, H.ok x) :
    Y.d (k+1) (H.prism (k+1) z) + H.prism k (X.d k z) =
      H.send true (k+1) z - H.send false (k+1) z := by
  apply Obj.on_support ((Y.d (k+1)).comp (H.prism (k+1)) + (H.prism k).comp (X.d k))
    (H.send true (k+1) - H.send false (k+1)) z
  exact fun x hx => H.boundary_gen (h x hx)

theorem cycle (z : X.Ch (k+1)) (h : ∀ x ∈ z.support, H.ok x) (hz : X.d k z = 0) :
    ∃ w : Y.Ch (k+2), Y.d (k+1) w = H.send true (k+1) z - H.send false (k+1) z := by
  refine ⟨H.prism (k+1) z,?_⟩
  simpa only [hz,map_zero,add_zero] using H.boundary z h

end FiniteOrderTools.Strip.Movie
