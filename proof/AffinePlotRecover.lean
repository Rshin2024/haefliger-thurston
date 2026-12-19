import AffinePlotLift

/-!
# Exact recovery of small normalized bar classes

Vertex evaluation of the lifted simplex yields its prescribed
normalized tuple. Lifting the vertex evaluation of a thin plot cycle
gives a homologous cycle in ordinary integral smooth chains.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Stairs
open Rapid Refinement Refinement.Tuples Finsupp

variable {X : Type} {n p : ℕ}

lemma section_grade (l : List X) (n : ℕ) (hl : l.length = n) :
    sectionRaw X n (word l) ∈ words (fun u => u.length = n) := by
  induction n generalizing l with
  | zero =>
    have e := List.length_eq_zero_iff.mp hl
    rw [e,section_nil]
    exact word_mem rfl
  | succ n ih =>
    cases l with
    | nil => simp at hl
    | cons x xs =>
      rw [section_cons]
      apply prepend_words (P:=fun u => u.length = n) (fun u hu => by rw [List.length_cons,hu])
      apply map_words _ (faces_words _)
      intro u hu
      exact ih u (by have := hu.length; omega)

lemma section_q {l : List X} (hl : l.length ≤ n) :
    q X (sectionRaw X n (word l)) = simplex l := by
  rw [simplex,← sub_eq_zero,← map_sub]
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    (removed_degenerate (section_difference n l hl))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma read_model {v : Fin (n+1) → Diff E} (h : Close v) :
    vertexRead n (rawModel v) = bar v := by
  rw [rawModel,vertexRead_atom]
  have e : vertices (affine (orient v)) = orient v := funext (affine_corner h.small (orient_last _))
  rw [e]
  exact bar_translate v (v (Fin.last n))⁻¹

theorem read_lift {v : Fin (n+1) → Diff E} (h : Close v) :
    vertexRead n (liftBar n (bar v)) = bar v := by
  let z := sectionRaw _ (n+1) (ordered n)
  have hz : z ∈ words (fun l => l.length = n+1) := section_grade _ _ List.length_ofFn
  have e : vertexRead n (render rawModel (reindex v z)) =
      (translations (Diff E)).q (q _ (reindex v z)) := by
    apply eq_of_span (f:=(vertexRead n).toAddMonoidHom.comp ((render rawModel).comp (reindex v)))
      (g:=(translations (Diff E)).q.comp ((q _).comp (reindex v))) _ hz
    rintro _ ⟨l,hl,rfl⟩
    obtain ⟨u,rfl⟩ := vector_of_length l hl
    change vertexRead n (render rawModel (reindex v (word (List.ofFn u)))) =
      (translations (Diff E)).q (q _ (reindex v (word (List.ofFn u))))
    rw [reindex_word,List.map_ofFn,render_vector,read_model (h.comp u)]
    rfl
  rw [liftBar_bar,e]
  unfold z
  rw [section_natural,ordered,reindex_word,List.map_ofFn,Function.comp_id,section_q List.length_ofFn.le]
  rfl

lemma lift_read_atom {σ : Plot E n} (h : Thin σ) :
    liftBar n (vertexRead n (atom σ)) = normalizePlots n (straight n (atom σ)) := by
  have hc : Close (vertices σ) := fun _ _ => h _ _
  rw [vertexRead_atom,lift_close hc,orient_fixed (show vertices σ (Fin.last n) = 1 from σ.based),
    straight_atom]

lemma lift_read (v : Chain E n) (h : ∀ σ ∈ v.support, Thin σ) :
    liftBar n (vertexRead n v) = normalizePlots n (straight n v) := by
  apply on_support ((liftBar n).toIntLinearMap.comp (vertexRead n))
    ((normalizePlots n).comp (straight n)) v
  exact fun σ hσ => lift_read_atom (h σ hσ)

theorem lift_read_cycle (v : Chain E (p+1)) (hv : differential p v = 0)
    (h : ∀ σ ∈ v.support, Thin σ) :
    ∃ u : Chain E (p+2), differential (p+1) u = liftBar (p+1) (vertexRead (p+1) v) - v := by
  have h₁ := traceStraight_boundary v h
  have h₂ := traceSection_boundary v
  rw [hv,map_zero,add_zero] at h₁ h₂
  refine ⟨normalizePlots (p+2) (traceStraight (p+1) v) + traceSection (p+1) v,?_⟩
  rw [map_add,normalizePlots_boundary,h₁,map_sub,h₂,lift_read v h,sub_add_sub_cancel]

theorem mesh_lift_cycle (v : Chain E (p+1)) (hv : differential p v = 0) (k : ℕ)
    (h : ∀ σ ∈ (split (p+1) k v).support, Thin σ) :
    barBoundary (vertexRead (p+1) (split (p+1) k v)) = 0 ∧
    ∃ u : Chain E (p+2), differential (p+1) u =
      liftBar (p+1) (vertexRead (p+1) (split (p+1) k v)) - v := by
  obtain ⟨a,b⟩ := split_cycle v hv k
  obtain ⟨u,hu⟩ := lift_read_cycle _ a h
  exact ⟨by rw [vertexRead_boundary,a,map_zero],u + traceMesh (p+1) k v,by
    rw [map_add,hu,b,sub_add_sub_cancel]⟩

end HaefligerThurston.AffinePlot.Stairs
