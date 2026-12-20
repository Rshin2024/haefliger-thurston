import FiniteSlotRead

/-!
# Binary spatial subdivision and its prism on actual plots
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Trees
open Placement.Linear Placement.Linear.Model
open Refinement Refinement.Tuples Diagram Diagram.Grid
open AffinePlot.Stairs (ordered ordered_boundary Built)

variable {m n k j : ℕ} {M : Model}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {B : Type} [Fintype B] [Nonempty B] (A : Action M) (s : Selectors E B)

abbrev Script (E : Type) := ∀ n : ℕ, Raw (Position E n)

def run (w : Script E) : (slots E M).A →+ (slots E M).A :=
  Model.extend (M:=slots E M) (fun n x => read A x (w n))

lemma run_gen (w : Script E) (x : (slots E M).obj n) :
    run A w (gen (M:=slots E M) x) = read A x (w n) := extend_gen _ x

def cut : (slots E M).A →+ (slots E M).A := run A (fun n => mesh E _ s.weights (ordered n))
def trace : (slots E M).A →+ (slots E M).A := run A (fun n => prism s.weights _ (ordered n))
def chunk (i : B) : (slots E M).A →+ (slots E M).A :=
  run A (fun n => (s.chunk i).op _ (ordered n))

omit [Nonempty B] in
lemma cut_gen (x : (slots E M).obj n) :
    cut A s (gen (M:=slots E M) x) = read A x (mesh E _ s.weights (ordered n)) := run_gen A _ x

omit [Nonempty B] in
lemma trace_gen (x : (slots E M).obj n) :
    trace A s (gen (M:=slots E M) x) = read A x (prism s.weights _ (ordered n)) := run_gen A _ x

lemma chunk_gen (i : B) (x : (slots E M).obj n) :
    chunk A s i (gen (M:=slots E M) x) = read A x ((s.chunk i).op _ (ordered n)) := run_gen A _ x

lemma decompose (z : (slots E M).A) : ∑ i, chunk A s i z = cut A s z := by
  rw [← AddMonoidHom.finsetSum_apply]
  apply on_gen (M:=slots E M)
  intro l x
  rw [AddMonoidHom.finsetSum_apply,cut_gen]
  simp_rw [chunk_gen]
  rw [←map_sum,s.decompose]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma mesh_terms (n : ℕ) :
    Built word (valid s.weights (n+1)) (Selectors.width B n) (mesh E _ s.weights (ordered n)) :=
  (s.typed_grid (Selectors.cuts B) (l:=List.ofFn (id : Fin (n+1) → _))
    List.length_ofFn).enlarge (fun _ h => h.2)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma prism_terms (n : ℕ) : Built word (valid s.weights (n+2)) (Selectors.cost B (n+1))
    (prism s.weights _ (ordered n)) := s.prism_width List.length_ofFn

lemma cut_block {z : (slots E M).A} (hz : z ∈ (slots E M).block n) :
    cut A s z ∈ (slots E M).block n := by
  apply map_of_span _ hz
  rintro _ ⟨x,rfl⟩
  rw [cut_gen]
  exact read_block _ _ (mesh_terms s n)

lemma trace_block {z : (slots E M).A} (hz : z ∈ (slots E M).block n) :
    trace A s z ∈ (slots E M).block (n+1) := by
  apply map_of_span _ hz
  rintro _ ⟨x,rfl⟩
  rw [trace_gen]
  exact read_block _ _ (prism_terms s n)

lemma cut_d_gen (x : (slots E M).obj (n+1)) (h : Safe s.weights (n+1) x.1) :
    (slots E M).d (cut A s (gen (M:=slots E M) x)) =
      cut A s ((slots E M).d (gen (M:=slots E M) x)) := by
  rw [cut_gen,read_d A (x:=x) h (mesh_terms s _),mesh_comm,ordered_boundary,d_succ,
    map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,map_zsmul,map_zsmul,←mesh_natural,read_change,cut_gen]

lemma trace_gen_boundary (x : (slots E M).obj (n+1)) (h : Safe s.weights (n+2) x.1) :
    (slots E M).d (trace A s (gen (M:=slots E M) x)) +
      trace A s ((slots E M).d (gen (M:=slots E M) x)) =
      gen (M:=slots E M) x - cut A s (gen (M:=slots E M) x) := by
  have e : trace A s ((slots E M).d (gen (M:=slots E M) x)) =
      read A x (prism s.weights _ (boundary _ (ordered (n+1)))) := by
    rw [d_succ,ordered_boundary,map_sum,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul,map_zsmul,map_zsmul,←prism_maps,read_change,trace_gen]
  rw [e,trace_gen,read_d A (x:=x) h (prism_terms s _),← map_add,homotopy,map_sub,
    read_const,cut_gen]

end HaefligerThurston.FiniteSlot.Trees
