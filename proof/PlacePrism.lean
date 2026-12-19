import PlaceModels

/-!
# The prism of an actual motion on a reduced assembly complex

The track may move the constant simplex. Subtracting the two constant
terms in each generator gives the required reduced prism identity.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Refinement AffinePlot
open AffinePlot.Stairs (slab slab_boundary)
open Model

structure Track {M : Model} (g : Model.Map M M) where
  walk : ∀ {n m}, M.obj n → (Fin (m+1) → Mark n) → M.obj m
  face : ∀ {n m} (x : M.obj n) (v : Fin (m+2) → Mark n) (i : Fin (m+2)),
    M.pull (walk x v) i.succAbove = walk x (v ∘ i.succAbove)
  side : ∀ {n m} (x : M.obj (n+1)) (i : Fin (n+2)) (v : Fin (m+1) → Mark n),
    walk (M.pull x i.succAbove) v = walk x (Prism.liftFace i ∘ v)
  start : ∀ {n} (x : M.obj n), walk x low = x
  finish : ∀ {n} (x : M.obj n), walk x high = g.f x

lemma prism_grade {X Y : Type} (f g : X → Y) (l : List X) :
    Tuples.prismWords f g l ∈ level Y l.length := by
  induction l with
  | nil => rw [Tuples.prismWords]; exact AddSubgroup.zero_mem _
  | cons x xs ih =>
    rw [Tuples.prismWords,List.length_cons]
    apply Tuples.prepend_words (P:=fun l => l.length = xs.length+1)
      (fun l h => by rw [List.length_cons,h])
    exact AddSubgroup.sub_mem _ (Tuples.word_mem (by rw [List.length_map,List.length_cons])) ih

lemma slab_grade (n : ℕ) : slab n ∈ level (Mark n) (n+1) := by
  rw [slab,Stairs.ordered,Tuples.prism_word]
  have e := prism_grade (low (n:=n)) high (List.ofFn id)
  rwa [List.length_ofFn] at e

namespace Track

variable {M : Model} {g : Model.Map M M} {n : ℕ} (H : Track g)

def put (x : M.obj n) := draw (fun _ v => red (H.walk x v))

lemma put_d (x : M.obj n) (z : Tuples.Raw (Mark n)) :
    M.d (H.put x z) = H.put x (Tuples.boundary _ z) := by
  apply draw_boundary (fun _ v => red (H.walk x v)) M.d _ _ z
  · exact fun _ => d_bottom (M.grade_le _ (red_mem _))
  · intro m v
    simp only [d_red,H.face]

lemma put_side (x : M.obj (n+1)) (i : Fin (n+2)) (z : Tuples.Raw (Mark n)) :
    H.put x (Tuples.reindex (Prism.liftFace i) z) = H.put (M.pull x i.succAbove) z := by
  rw [put,put,draw_reindex]
  simp only [H.side]

def prism : M.A →+ M.A := Model.extend (fun n x => H.put x (slab n))

lemma prism_gen (x : M.obj n) : H.prism (gen x) = H.put x (slab n) := extend_gen _ _

lemma prism_grade {z : M.A} (hz : z ∈ M.block n) : H.prism z ∈ M.grade (n+1) := by
  apply map_of_span _ hz
  rintro _ ⟨x,rfl⟩
  rw [H.prism_gen]
  exact draw_span _ (fun _ => red_mem _) (slab_grade n)

lemma prism_boundary_gen (x : M.obj (n+1)) :
    M.d (H.prism (gen x)) + H.prism (M.d (gen x)) =
      g.linear (M.clean (gen x)) - M.clean (gen x) := by
  have e := congrArg (H.put x) (slab_boundary n)
  rw [map_add,map_sub] at e
  rw [H.prism_gen,H.put_d,d_succ,clean_gen,Map.linear_red]
  simp only [map_sum,map_zsmul,H.put_side,H.prism_gen] at e ⊢
  have he (v : Fin (n+2) → Mark (n+1)) :
      H.put x (Tuples.word (List.ofFn v)) = red (H.walk x v) := draw_vector _ _
  rwa [he,he,H.finish,H.start] at e

theorem prism_boundary {z : M.A} (hz : z ∈ M.grade (n+1)) :
    g.linear z - z = M.d (H.prism z) + H.prism (M.d z) := by
  have e : M.d (H.prism z) + H.prism (M.d z) = g.linear (M.clean z) - M.clean z := by
    apply eq_of_span (f:=M.d.comp H.prism + H.prism.comp M.d)
      (g:=g.linear.comp M.clean - M.clean) _ (M.grade_le _ hz)
    rintro _ ⟨x,rfl⟩
    exact H.prism_boundary_gen x
  rw [clean_grade hz] at e
  exact e.symm

def motion (H : Track g) (n : ℕ) : Assembly.Motion M.complex (n+1) where
  act := g.linear
  upper := H.prism
  lower := H.prism
  grade _ hz := H.prism_grade (M.grade_le _ hz)
  prism _ hz := H.prism_boundary hz

end Track
end HaefligerThurston.Placement.Linear
