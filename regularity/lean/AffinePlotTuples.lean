import AffinePlotFinite
import RefinementNormalize

/-!
# Evaluation into normalized tuples modulo constant right translation

The target is the actual tuple quotient used by the refinement algebra.
Adjacent repeated vertices give zero. Replacing a whole tuple by a
constant right translate has no effect on its class.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Stairs
open Rapid Refinement Refinement.Tuples Finsupp

variable {G : Type} [Group G] {n p : ℕ}

abbrev Bar (G : Type) [Group G] := (translations G).Coinv

def barBoundary : Bar G →+ Bar G := (Tuples.right G).induced

def bar (v : Fin (n+1) → G) : Bar G := (translations G).q (simplex (List.ofFn v))

lemma bar_degenerate {v : Fin (n+1) → G} (h : Degenerate (List.ofFn v)) : bar v = 0 := by
  rw [bar,simplex_degenerate h,map_zero]

lemma bar_translate (v : Fin (n+1) → G) (g : G) : bar (fun i => v i * g) = bar v := by
  have e : (translations G).op g (simplex (List.ofFn v)) = simplex (List.ofFn (fun i => v i*g)) := by
    change induced _ _ = _
    rw [induced_simplex,List.map_ofFn]
    rfl
  rw [bar,bar,← e,← sub_eq_zero,← map_sub,Translations.q_zero]
  exact AddSubgroup.subset_closure ⟨g,_,rfl⟩

lemma bar_boundary (v : Fin (n+2) → G) :
    barBoundary (bar v) = ∑ i : Fin (n+2), (-1:ℤ)^i.val • bar (fun j => v (i.succAbove j)) := by
  change (translations G).q (Tuples.d G (simplex (List.ofFn v))) = _
  rw [simplex,d_q,boundary_word,vector_faces]
  simp only [map_sum,map_zsmul,bar,simplex]

lemma barBoundary_sq (v : Bar G) : barBoundary (barBoundary v) = 0 := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (translations G).relations v
  change (translations G).q (Tuples.d G (Tuples.d G z)) = 0
  rw [d_sq,map_zero]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {b r : ℕ} {δ : ℝ}

def vertexRead (n : ℕ) : Chain E n →ₗ[ℤ] Bar (Diff E) :=
  linearCombination ℤ (fun σ => bar (vertices σ))

lemma vertexRead_atom (σ : Plot E n) :
    vertexRead n (atom σ) = bar (vertices σ) := by
  rw [vertexRead,AffinePlot.atom,linearCombination_single,one_smul]

lemma vertices_face (σ : Plot E (n+1)) (i : Fin (n+2)) :
    bar (vertices (σ.face i)) = bar (fun j => vertices σ (i.succAbove j)) := by
  unfold vertices
  simp only [Plot.face_vertex,bar_translate]

theorem vertexRead_boundary (v : Chain E (n+1)) :
    barBoundary (vertexRead (n+1) v) = vertexRead n (differential n v) := by
  apply on_support (barBoundary.toIntLinearMap.comp (vertexRead (n+1)))
    ((vertexRead n).comp (differential n)) v
  intro σ _
  change barBoundary (vertexRead (n+1) (atom σ)) = vertexRead n (differential n (atom σ))
  rw [vertexRead_atom,bar_boundary,differential_atom]
  simp only [map_sum,map_zsmul,vertexRead_atom,vertices_face]

def Input (b r : ℕ) (δ : ℝ) (v : Fin (p+1) → Diff E) :=
  v (Fin.last p) = 1 ∧ (∀ i, Inside (v i).val b) ∧
    ∀ i j, gauge (v i * (v j)⁻¹) r ≤ δ

lemma Tight.input {σ : Plot E p} (h : Tight b r δ σ) : Input b r δ (vertices σ) :=
  ⟨σ.based,fun _ => h.1 _,fun _ _ => h.2 _ _⟩

lemma vertexRead_built {v : Chain E p} (h : Built atom (Tight b r δ) n v) :
    Built (bar (n:=p)) (Input b r δ) n (vertexRead p v) := by
  apply h.map (vertexRead p).toAddMonoidHom
  intro σ hσ
  change Built _ _ _ (vertexRead p (atom σ))
  rw [vertexRead_atom]
  exact .atom hσ.input

lemma Input.gauge {v : Fin (p+1) → Diff E} (h : Input b r δ v) (i : Fin (p+1)) :
    Rapid.gauge (v i) r ≤ δ := by
  have he := h.2.2 i (Fin.last p)
  rwa [h.1,inv_one,mul_one] at he

end HaefligerThurston.AffinePlot.Stairs
