import PathsOutputEvents

/-!
# The boundary equation at any destination label

The diagonal is one vertical differential with the sign of the
horizontal height. Off the diagonal each term is the action of one
specified normalized letter at a higher key. The finite sum may
include adjacent stages in either direction.
-/

noncomputable section
namespace HaefligerThurston.Paths.Run
open Wall Refinement Refinement.Tuples Fourier Fourier.Tower Smooth Sheets
open Finsupp (single singleAddHom)
open scoped Classical Diagram

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {ν : J} {t m a : ℕ} {R : Gauge.Rates}
  {x : Normal (Actual ι)} (Z : Run τ L ν t R m a x)

def value (q : Z.Key) := Z.lift.value (Z.level q) q

def transition (q u : Z.Key) (z : Bundle ι) :=
  ∑ v ∈ (Z.events q).support, if v.1=u then
    Z.events q v • (W ι).act ((Manual.letters ι).atom v.2) z else 0

lemma action_at (q u : Z.Key) (z : Bundle ι) :
    (W ι).run Z.matrix (single q z) u =
      single q (sign _ (Z.height q) ((W ι).d z)) u + Z.transition q u z := by
  rw [Z.action,Finsupp.add_apply,Finsupp.finsetSum_apply,transition]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finsupp.smul_apply,Finsupp.single_apply]
  split
  · rfl
  · rw [smul_zero]

lemma transition_value (q u : Z.Key) (z : Bundle ι) :
    Z.transition q u z = (W ι).act (Z.matrix.row q u) z := by
  apply add_left_cancel (a:=single q (sign _ (Z.height q) ((W ι).d z)) u)
  rw [← Z.action_at,Left.run_single,Finsupp.add_apply,Left.attach_apply]

lemma level_start : Z.level Z.start=0 := Z.source.matrix.first

lemma height_start : Z.height Z.start=0 := rfl

lemma output_at (u : Z.Key) :
    ∑ i ∈ Pos.window (reach Q.d) (Z.level u), ∑ q ∈ Z.lift.used i,
      (W ι).run Z.matrix (single q (Z.lift.value i q)) u =
      single Z.start (sourceValue (x:=x)) u := by
  have h := DFunLike.congr_fun (Z.sum_boundary (Z.level u)) u
  rw [Finsupp.finsetSum_apply] at h
  refine Eq.trans (Finset.sum_congr rfl ?_) (h.trans ?_)
  · intro i _
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_congr rfl (fun _ _ => by rw [band_zero_iff,ite_eq_left rfl])
  split
  · rfl
  rename_i e
  exact (Finsupp.single_eq_of_ne (fun a : u=Z.start => e ((congrArg Z.level a).trans Z.level_start))).symm

lemma diagonal_row (i : ℕ) (u : Z.Key) :
    ∑ q ∈ Z.lift.used i, single q (sign _ (Z.height q) ((W ι).d (Z.lift.value i q))) u =
      sign _ (Z.height u) ((W ι).d (Z.lift.value i u)) := by
  rw [Finset.sum_eq_single u,Finsupp.single_eq_same]
  · intro q _ ne
    exact Finsupp.single_eq_of_ne ne.symm
  intro h
  have e := not_not.mp (mt (Z.lift.used_iff i u).mpr h)
  rw [e,map_zero,map_zero,Finsupp.single_zero,Finsupp.zero_apply]

lemma diagonal_at (u : Z.Key) :
    ∑ i ∈ Pos.window (reach Q.d) (Z.level u),
      (∑ q ∈ Z.lift.used i, single q (sign _ (Z.height q) ((W ι).d (Z.lift.value i q))) u) =
      sign _ (Z.height u) ((W ι).d (Z.value u)) := by
  simp only [Z.diagonal_row]
  rw [Finset.sum_eq_single_of_mem (Z.level u) (Pos.in_window.mpr (Near.self _ _))]
  · rfl
  intro i _ h
  have e : Z.lift.value i u=0 := by
    by_contra ne
    exact h (Z.layer_stage (q:=u) ((Z.lift.used_iff i u).mpr ne)).symm
  rw [e,map_zero,map_zero]

theorem event_boundary (u : Z.Key) :
    sign _ (Z.height u) ((W ι).d (Z.value u)) +
      (∑ i ∈ Pos.window (reach Q.d) (Z.level u), ∑ q ∈ Z.lift.used i,
        Z.transition q u (Z.lift.value i q)) = single Z.start (sourceValue (x:=x)) u := by
  have e := Z.output_at u
  simp only [Z.action_at,Finset.sum_add_distrib,Z.diagonal_at] at e
  exact e

theorem slot_boundary (u : Z.Key) :
    sign _ (Z.height u) ((W ι).d (Z.value u)) +
      (∑ i ∈ Pos.window (reach Q.d) (Z.level u), ∑ q ∈ Z.lift.used i,
        (W ι).act (Z.matrix.row q u) (Z.lift.value i q)) = single Z.start (sourceValue (x:=x)) u := by
  simpa only [Z.transition_value] using Z.event_boundary u

end HaefligerThurston.Paths.Run
