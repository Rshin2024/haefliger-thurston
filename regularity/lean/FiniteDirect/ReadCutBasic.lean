import FiniteDirect.Order
import FiniteDirect.GermFiber
import FiniteCritical.HurFaces

/-!
# Interior cuts of a fat simplex

The barycentric weights partition the interval in order. A real cut is
live when it lies strictly inside one of the resulting intervals.
Inserting a zero weight preserves the live cuts and their chosen vertices.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.ReadCut
open scoped Topology unitInterval
open Hur (S insert insert_zero insert_other)
open Filter
variable {k : ℕ} {t : S k} {r : ℝ} {i j : IX k}

/-- Starting position of a vertex in the weighted interval. -/
def left (t : S k) (i : IX k) : ℝ := ∑ j, if j < i then t.val j else 0

def At (t : S k) (r : ℝ) (i : IX k) : Prop :=
  left t i < r ∧ r < left t i + t.val i

omit [FiniteDirect.Regularity] in
lemma at_pos (h : At t r i) : 0 < t.val i :=
  by linarith [h.1,h.2]

omit [FiniteDirect.Regularity] in
lemma at_exists (h : 0 < t.val i) : ∃ r, At t r i :=
  exists_between (lt_add_of_pos_right (left t i) h)

omit [FiniteDirect.Regularity] in
lemma right_le_left (t : S k) (h : i < j) : left t i + t.val i ≤ left t j := by
  have e : t.val i = ∑ l, if l = i then t.val l else 0 := by simp
  unfold left
  rw [e,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro l _
  rcases lt_trichotomy l i with d|rfl|d
  · simp [d,d.ne,d.trans h]
  · simp [h]
  · simp only [ite_eq_right d.not_gt,ite_eq_right d.ne',add_zero]
    split
    · exact t.property.1 l
    · exact le_rfl

omit [FiniteDirect.Regularity] in
lemma at_unique (h : At t r i) (g : At t r j) : i = j := by
  rcases lt_trichotomy i j with e|e|e
  · exact ((h.2.trans_le (right_le_left t e)).not_ge g.1.le).elim
  · exact e
  · exact ((g.2.trans_le (right_le_left t e)).not_ge h.1.le).elim

omit [FiniteDirect.Regularity] in
lemma continuous_left (i : IX k) : Continuous (fun t : S k => left t i) := by
  unfold left
  apply continuous_finsetSum
  intro j _
  by_cases h : j < i
  · simp only [ite_eq_left h]
    exact (continuous_apply j).comp continuous_subtype_val
  · simp only [ite_eq_right h]
    exact continuous_const

omit [FiniteDirect.Regularity] in
lemma at_open (r : ℝ) (i : IX k) : IsOpen {t : S k | At t r i} :=
  (isOpen_lt (continuous_left i) (continuous_const (y := r))).inter
    (isOpen_lt continuous_const ((continuous_left i).add ((continuous_apply i).comp continuous_subtype_val)))

omit [FiniteDirect.Regularity] in
lemma left_insert (p : IX (k+1)) (t : S k) (i : IX k) :
    left (insert p t) (p.succAbove i) = left t i := by
  unfold left
  rw [Fin.sum_univ_succAbove _ p]
  simp [Fin.succAbove_lt_succAbove_iff]

omit [FiniteDirect.Regularity] in
lemma at_insert (p : IX (k+1)) :
    At (insert p t) r (p.succAbove i) ↔ At t r i := by
  simp [At,left_insert]

omit [FiniteDirect.Regularity] in
lemma exists_insert (p : IX (k+1)) :
    (∃ j, At (insert p t) r j) ↔ ∃ i, At t r i := by
  constructor
  · rintro ⟨j,h⟩
    have e : j ≠ p := by
      rintro rfl
      simpa using at_pos h
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq e
    exact ⟨i,(at_insert p).mp h⟩
  · rintro ⟨i,h⟩
    exact ⟨p.succAbove i,(at_insert p).mpr h⟩

/-- Descend an interval test through all zero-weight face identifications. -/
def Live (D : Diagram) (r : ℝ) (z : D.Space) : Prop :=
  Quot.lift (fun p : D.Pieces => ∃ i, At p.2.1 r i)
    (by rintro _ _ g; cases g with | face p t a => exact propext (exists_insert p)) z

omit [FiniteDirect.Regularity] in
lemma live_cell (D : Diagram) (r : ℝ) (t : S k) (a : D.obj k) :
    Live D r (D.cell t a) ↔ ∃ i, At t r i := Iff.rfl

omit [FiniteDirect.Regularity] in
lemma at_live (h : At t r i) (D : Diagram) (a : D.obj k) :
    Live D r (D.cell t a) := ⟨i,h⟩

omit [FiniteDirect.Regularity] in
lemma exists_live (D : Diagram) (z : D.Space) : ∃ r, Live D r z := by
  induction z using Quot.ind with
  | mk p =>
    obtain ⟨k,t,a⟩ := p
    have e : ∃ i, 0 < t.val i := by
      by_contra! h
      have hz := Finset.sum_nonpos (s := Finset.univ) (fun i _ => h i)
      rw [t.property.2] at hz
      exact one_pos.not_ge hz
    obtain ⟨i,hi⟩ := e
    obtain ⟨r,hr⟩ := at_exists hi
    exact ⟨r,at_live hr D a⟩

omit [FiniteDirect.Regularity] in
lemma open_cells (D : Diagram) {U : Set D.Space}
    (h : ∀ k, IsOpen {x : S k × D.obj k | D.cell x.1 x.2 ∈ U}) : IsOpen U := by
  change IsOpen (Quot.mk D.Glue ⁻¹' U)
  exact isOpen_sigma_iff.mpr h

omit [FiniteDirect.Regularity] in
lemma isOpen_live (D : Diagram) (r : ℝ) : IsOpen {z | Live D r z} := by
  apply open_cells D
  intro k
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro x ⟨i,hi⟩
  exact ⟨Prod.fst ⁻¹' {t : S k | At t r i},fun _ g => ⟨i,g⟩,
    (at_open r i).preimage continuous_fst,hi⟩

omit [FiniteDirect.Regularity] in
/-- Test continuity on an open subspace by pulling back to every cell. -/
lemma continuousAt_cells {D : Diagram} {Y : Type} [TopologicalSpace Y]
    {F : D.Space → Y} {U : Set D.Space} (ho : IsOpen U)
    (h : ∀ k (p : S k × D.obj k), D.cell p.1 p.2 ∈ U →
      ContinuousAt (fun x : S k × D.obj k => F (D.cell x.1 x.2)) p)
    {z : D.Space} (hz : z ∈ U) : ContinuousAt F z := by
  apply tendsto_nhds.mpr
  intro V hv hV
  have op : IsOpen (U ∩ F ⁻¹' V) := by
    apply open_cells D
    intro k
    apply isOpen_iff_mem_nhds.mpr
    rintro p ⟨hp,hp'⟩
    exact inter_mem ((ho.preimage (D.cell_continuous k)).mem_nhds hp)
      ((h k p hp).preimage_mem_nhds (hv.mem_nhds hp'))
  exact mem_of_superset (op.mem_nhds ⟨hz,hV⟩) Set.inter_subset_right

open scoped Classical in
/-- A total selector. Outside the live set its value is irrelevant. -/
def pick (t : S k) (r : ℝ) : IX k := if h : ∃ i, At t r i then h.choose else 0

omit [FiniteDirect.Regularity] in
lemma pick_eq (h : At t r i) : pick t r = i := by
  have g : ∃ j, At t r j := ⟨i,h⟩
  unfold pick
  rw [dite_eq_left g]
  exact at_unique g.choose_spec h

end FiniteOrderTools.FiniteGerms.ReadCut
