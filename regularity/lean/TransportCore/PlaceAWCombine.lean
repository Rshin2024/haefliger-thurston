import TransportCore.PlaceAWContraction

/-!
# The mixed product formula on actual integral chains

Combine the diagonal homotopy with the partial primitive on the first
ordered face. All terms involving lower faces use precisely the same
operator in the preceding degree.
-/

noncomputable section
namespace FiniteOrderTools.Placement.Linear.Pairing
open Refinement Model
open AffinePlot.Stairs (ordered ordered_boundary divide divide_cons cuts)

variable {M N L : Model} {n p m : ℕ} (F : Pairing M N L)

lemma assisted_map (x : M.obj n) (y : N.obj n) (v : Fin (m+1) → Fin (n+1))
    (u l : List (Fin (m+1))) :
    F.assisted (M.pull x v) (N.pull y v) u l = F.assisted x y (u.map v) (l.map v) := by
  rw [assisted,assisted,← simplex_map,← simplex_map,Tuples.reindex_word,Tuples.reindex_word]

lemma diagonal_mixed (x : M.obj n) (y : N.obj n) :
    F.paired x y (Diagonal.diag _ (ordered n)) = F.mixed x y := by
  rw [Diagonal.diag,ordered,Tuples.reindex_word,List.map_ofFn,paired,draw_vector]
  change F.mixed (M.pull x id) (N.pull y id) = _
  rw [M.identity,N.identity]

lemma divided (n : ℕ) : divide _ (ordered n) = cuts [] (ord n) := by
  rw [ordered,ord,List.ofFn_succ,divide_cons]

def lower (x : M.obj n) (y : N.obj n) (k : ℕ) :=
  Cut.back (F.assisted x y) [] + (F.paired x y).comp (Diagonal.trace _ k)

lemma lower_map (x : M.obj n) (y : N.obj n) (v : Fin (m+1) → Fin (n+1))
    (k : ℕ) (z : Tuples.Raw (Fin (m+1))) :
    F.lower x y k (Tuples.reindex v z) = F.lower (M.pull x v) (N.pull y v) k z := by
  rw [lower,lower,AddMonoidHom.add_apply,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply,← Diagonal.trace_map,F.paired_map,
    Cut.natural_back _ _ _ (F.assisted_map x y v)]

def trace (x : M.obj n) (y : N.obj n) := F.lower x y (n+1) (ordered n)

lemma trace_eq (x : M.obj n) (y : N.obj n) :
    F.trace x y = F.correct x y + F.paired x y (Diagonal.trace _ (n+1) (ordered n)) := by
  rw [trace,lower,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,ordered,Cut.back_word]
  rfl

lemma trace_grade (x : M.obj n) (y : N.obj n) : F.trace x y ∈ L.grade (n+1) := by
  rw [trace_eq]
  exact AddSubgroup.add_mem _ (F.correct_grade x y)
    (F.paired_grade _ _ (Diagonal.trace_grade (vector_grade id)))

theorem trace_boundary (low : Assembly.Basis.AcyclicBelow M.complex p) (x : M.obj p) (y : N.obj p) :
    L.d (F.trace x y) + F.lower x y p (Tuples.boundary _ (ordered p)) = F.mixed x y := by
  have hd : Tuples.boundary _ (Diagonal.trace _ (p+1) (ordered p)) =
      Diagonal.difference (Diagonal.trace _ p) (ordered p) :=
    Diagonal.trace_d _ _ List.length_ofFn
  have e := F.correct_boundary low x y
  rw [trace_eq,map_add,F.paired_d,hd,Diagonal.difference_apply,map_sub,map_sub,
    F.diagonal_mixed,divided,lower,AddMonoidHom.add_apply,AddMonoidHom.comp_apply]
  rw [show Tuples.boundary _ (ordered p) = Tuples.faces (ord p) from Tuples.boundary_word _]
  rw [← e]
  abel

theorem trace_succ (low : Assembly.Basis.AcyclicBelow M.complex (n+1))
    (x : M.obj (n+1)) (y : N.obj (n+1)) :
    L.d (F.trace x y) +
      ∑ i : Fin (n+2), (-1:ℤ)^i.val • F.trace (M.pull x i.succAbove) (N.pull y i.succAbove) =
      F.mixed x y := by
  have e := F.trace_boundary low x y
  rw [ordered_boundary,map_sum] at e
  simp only [map_zsmul,F.lower_map] at e
  exact e

end FiniteOrderTools.Placement.Linear.Pairing
