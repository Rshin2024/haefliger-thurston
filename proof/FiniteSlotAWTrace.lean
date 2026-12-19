import FiniteSlotAWStep

/-!
# Chain homotopy identity on each admissible pair
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Relative
open Placement.Linear Placement.Linear.Model
open Placement.Linear.Pairing (ord ord_length divided)
open Refinement.Tuples
open AffinePlot.Stairs (ordered ordered_boundary cuts)

variable {M N L : Model} {A : Action M} {J : Type} {n m p : ℕ}
  (F : Placement.Linear.Pairing M N L) {P : M.A →+ M.A}
  {Q : Equations A J} {B : Faces M}

def correction (P : M.A →+ M.A) (x : M.obj p) (a : N.obj p) :=
  Cut.run (aux F P x a) [] (ord p)

lemma correction_delta (hp : Q.Primitive B p P) {x y : M.obj p} (h : Q.compact.same x y)
    (hx : x ∈ B.label p) (hy : y ∈ B.label p) (a : N.obj p) :
    L.d (correction F P x a - correction F P y a) +
      (Cut.back (aux F P x a) [] (faces (ord p)) - Cut.back (aux F P y a) [] (faces (ord p))) =
    F.paired x a (cuts [] (ord p)) - F.paired y a (cuts [] (ord p)) := by
  rw [correction,correction,← run_sub,← F.direct_run,← F.direct_run,← run_sub,
    ← Cut.split_boundary _ (empty_right F P x a) (empty_left F P x a),
    ← Cut.split_boundary _ (empty_right F P y a) (empty_left F P y a),← run_delta_sub]
  apply Cut.compare
  intro s i t e
  apply aux_step F hp h hx hy
  have he := congrArg List.length e
  simp only [List.nil_append,ord_length,List.length_append,List.length_cons] at he
  omega

def lower (P : M.A →+ M.A) (x : M.obj n) (a : N.obj n) (k : ℕ) :=
  Cut.back (aux F P x a) [] + (F.paired x a).comp (Diagonal.trace _ k)

def trace (P : M.A →+ M.A) (x : M.obj n) (a : N.obj n) :=
  lower F P x a (n+1) (ordered n)

lemma lower_map (P : M.A →+ M.A) (x : M.obj n) (a : N.obj n) (v : Fin (m+1) → Fin (n+1))
    (k : ℕ) (z : Raw (Fin (m+1))) :
    lower F P x a k (reindex v z) = lower F P (M.pull x v) (N.pull a v) k z := by
  rw [lower,lower,AddMonoidHom.add_apply,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply,← Diagonal.trace_map,F.paired_map,
    Cut.natural_back _ _ _ (aux_change F P x a v)]

lemma trace_eq (P : M.A →+ M.A) (x : M.obj p) (a : N.obj p) :
    trace F P x a =
      correction F P x a + F.paired x a (Diagonal.trace _ (p+1) (ordered p)) := by
  rw [trace,lower,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,ordered,Cut.back_word]
  rfl

lemma trace_delta (hp : Q.Primitive B p P) {x y : M.obj p} (h : Q.compact.same x y)
    (hx : x ∈ B.label p) (hy : y ∈ B.label p) (a : N.obj p) :
    L.d (trace F P x a - trace F P y a) +
      (lower F P x a p (boundary _ (ordered p)) - lower F P y a p (boundary _ (ordered p))) =
      F.mixed x a - F.mixed y a := by
  have hd : boundary _ (Diagonal.trace _ (p+1) (ordered p)) =
      Diagonal.difference (Diagonal.trace _ p) (ordered p) :=
    Diagonal.trace_d _ _ List.length_ofFn
  have e := correction_delta F hp h hx hy a
  simp only [trace_eq,map_sub,map_add,F.paired_d,hd,Diagonal.difference_apply,
    F.diagonal_mixed,divided,lower,AddMonoidHom.add_apply,AddMonoidHom.comp_apply]
  rw [show boundary _ (ordered p) = faces (ord p) from boundary_word _]
  rw [map_sub] at e
  rw [sub_eq_iff_eq_add.mp e.symm]
  abel

lemma trace_succ (hp : Q.Primitive B (n+1) P) {x y : M.obj (n+1)}
    (h : Q.compact.same x y) (hx : x ∈ B.label (n+1)) (hy : y ∈ B.label (n+1)) (a : N.obj (n+1)) :
    L.d (trace F P x a - trace F P y a) +
      ((∑ i : Fin (n+2), (-1:ℤ)^i.val • trace F P (M.pull x i.succAbove) (N.pull a i.succAbove)) -
       (∑ i : Fin (n+2), (-1:ℤ)^i.val • trace F P (M.pull y i.succAbove) (N.pull a i.succAbove))) =
      F.mixed x a - F.mixed y a := by
  have e := trace_delta F hp h hx hy a
  rw [ordered_boundary,map_sum,map_sum] at e
  simp only [map_zsmul,lower_map] at e
  exact e

end HaefligerThurston.FiniteSlot.Relative
