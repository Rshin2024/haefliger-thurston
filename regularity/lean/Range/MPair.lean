import Range.MPairBridge
import Range.MVariantEquiv
import Range.MErase

/-! Erasing the extra block kills the difference of two variants.
Erasing any other block commutes with the difference. -/
noncomputable section
namespace HTRange
open FiniteTransport FiniteOrderTools.Placement.Linear

variable {n r k p : ℕ} {M : Marks} {U : Set (E n)}

theorem pair_first_old (i : M.B) (x : YObj n r (M.plus 1) U k) :
    (x.erased (some i)).firstRow = x.firstRow.erased i := by
  apply YObj.ext
  · rfl
  intro j l
  change (x.erased (some i)).entry (some j) l = _
  by_cases h : j = i
  · subst j
    exact (x.erased_self (some i) l).trans (x.firstRow.erased_self i l).symm
  · exact (x.erased_other (show some j ≠ some i from fun e => h (Option.some.inj e)) l).trans
      (x.firstRow.erased_other h l).symm

theorem pair_second_old (i : M.B) (x : YObj n r (M.plus 1) U k) :
    (x.erased (some i)).variants.row 1 = (x.variants.row 1).erased i := by
  apply pair_row_old x.variants (x.erased (some i)).variants i
  · exact pair_first_old i x
  · exact x.erased_other (show (none : Option M.B) ≠ some i from by simp) (0 : Fin 1)

theorem pair_equal_new (x : YObj n r (M.plus 1) U k) :
    (x.erased none).variants.row 1 = (x.erased none).variants.row 0 :=
  pair_row_new _ (x.erased_self none (0 : Fin 1))

/-- Compare two bases by storing the second in a new block of length one. -/
def pairDiff (n r : ℕ) (M : Marks) (U : Set (E n)) :
    (Y n r (M.plus 1) U).A →+ (Y n r M U).A :=
  (readOne n r M U).linear.comp ((hd n r M U 1).comp (assemble n r M U 1).linear)

theorem pairDiff_gen (x : YObj n r (M.plus 1) U k) :
    pairDiff n r M U (Model.gen (M := Y n r (M.plus 1) U) x) =
      Model.gen (M := Y n r M U) (x.variants.row 1) -
      Model.gen (M := Y n r M U) x.firstRow := by
  rw [pairDiff, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    (assemble n r M U 1).linear_gen x]
  exact readOne_hd_gen x.variants

theorem pairDiff_erase_old (i : M.B) (z : (Y n r (M.plus 1) U).A) :
    pairDiff n r M U ((erase n r (M.plus 1) U (some i)).linear z) =
      (erase n r M U i).linear (pairDiff n r M U z) := by
  apply Model.on_gen
    (f := (pairDiff n r M U).comp (erase n r (M.plus 1) U (some i)).linear)
    (g := (erase n r M U i).linear.comp (pairDiff n r M U))
  intro j x
  change YObj n r (M.plus 1) U j at x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    (erase n r (M.plus 1) U (some i)).linear_gen x, erase_apply (some i) x,
    pairDiff_gen (x.erased (some i)), pairDiff_gen x, map_sub,
    (erase n r M U i).linear_gen (x.variants.row 1),
    (erase n r M U i).linear_gen x.firstRow, pair_second_old i x, pair_first_old i x]
  rfl

theorem pairDiff_erase_new (z : (Y n r (M.plus 1) U).A) :
    pairDiff n r M U ((erase n r (M.plus 1) U none).linear z) = 0 := by
  apply Model.on_gen
    (f := (pairDiff n r M U).comp (erase n r (M.plus 1) U none).linear) (g := 0)
  intro j x
  change YObj n r (M.plus 1) U j at x
  rw [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply,
    (erase n r (M.plus 1) U none).linear_gen x, erase_apply none x,
    pairDiff_gen (x.erased none), pair_equal_new x]
  exact sub_self _

theorem pairDiff_P (L : List (M.plus 1).B) {z : (Y n r (M.plus 1) U).A}
    (hz : Active (pairDiff n r M U z)) :
    pairDiff n r M U (P n r (M.plus 1) U L z) = pairDiff n r M U z := by
  induction L with
  | nil => rw [P_nil]
  | cons i L ih =>
    rw [P_cons, map_sub, ih]
    cases i with
    | none => rw [pairDiff_erase_new, sub_zero]
    | some i => rw [pairDiff_erase_old, ih, hz i, sub_zero]

theorem pairDiff_select (v : (N n r M U 2).A) :
    pairDiff n r M U ((select n r M U 1).linear v) =
      (readOne n r M U).linear (hd n r M U 1 v) := by
  have he : (assemble n r M U 1).linear ((select n r M U 1).linear v) = v :=
    pair_linear_inverse (select n r M U 1) (assemble n r M U 1)
      (fun _ x => assemble_select x) v
  rw [pairDiff, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, he]

/-- A cycle on two variants with active difference lifts to an active cycle
on the enlarged marked model, with exactly the same difference. -/
theorem pair_active {v : (N n r M U 2).A}
    (hv : v ∈ (N n r M U 2).complex.cycles p)
    (ha : Active ((readOne n r M U).linear (hd n r M U 1 v))) :
    ∃ x ∈ (Y n r (M.plus 1) U).complex.cycles p,
      Active x ∧ hd n r M U 1 ((assemble n r M U 1).linear x) = hd n r M U 1 v := by
  let L := allMarks (M.plus 1)
  let z := (select n r M U 1).linear v
  have hz : z ∈ (Y n r (M.plus 1) U).complex.cycles p :=
    (select n r M U 1).chain.onCycles p hv
  have eq : pairDiff n r M U z = (readOne n r M U).linear (hd n r M U 1 v) :=
    pairDiff_select v
  refine ⟨_, P_cycle L hz, P_active L (mem_allMarks _) z, ?_⟩
  apply readOne_injective
  exact (pairDiff_P L (show Active (pairDiff n r M U z) by rw [eq]; exact ha)).trans eq

end HTRange
