import FiniteDirect.Order
import FiniteDirect.LiftFrameWeights

/-! The cone on homogeneous vertex frames, relative to zero-weight face maps. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.LiftFrame
open scoped Topology unitInterval
open Hur
variable {m : ℕ} {G : Type} [Group G]

def ratios (M : IX m → G) : Lists G m :=
  ⟨fun i j => M j * (M i)⁻¹,fun i => mul_inv_cancel _,
    fun i j k => by rw [←mul_assoc,inv_mul_cancel_right]⟩

def append (M : IX m → G) : IX (m+1) → G :=
  Fin.snoc (α := fun _ => G) M 1

omit [FiniteDirect.Regularity] in
@[simp] lemma append_first (M : IX m → G) (i : IX m) :
    append M i.castSucc = M i := by simp only [append,Fin.snoc_castSucc]

omit [FiniteDirect.Regularity] in
@[simp] lemma append_last (M : IX m → G) :
    append M (Fin.last (m+1)) = 1 := by simp only [append,Fin.snoc_last]

omit [FiniteDirect.Regularity] in
lemma face_append (M : IX (m+1) → G) (i : IX (m+1)) :
    append M ∘ i.castSucc.succAbove = append (M ∘ i.succAbove) := by
  funext j
  cases j using Fin.lastCases with
  | last => rw [Function.comp_apply,raised_last,append_last,append_last]
  | cast k => rw [Function.comp_apply,Fin.castSucc_succAbove_castSucc,
      append_first,append_first,Function.comp_apply]

variable [TopologicalSpace G]

omit [FiniteDirect.Regularity] in
lemma only_last (t : S m) (a : Lists G m)
    (h : ∀ i : IX m, i ≠ Fin.last m → t.val i = 0) :
    (bar G).cell t a = (bar G).point (neutral G 0) := by
  induction m with
  | zero =>
    let _ : Unique (Fin (0+1)) := ⟨⟨0⟩,by intro i; apply Fin.ext; change i.val = 0; omega⟩
    have ha : a = neutral G 0 := by
      apply Subtype.ext
      funext i j
      rw [Subsingleton.elim j i]
      exact a.property.identity i
    have ht : t = stdSimplex.vertex 0 := by
      apply Subtype.ext
      funext i
      exact (stdSimplex.eq_one_of_unique t i).trans (stdSimplex.eq_one_of_unique _ i).symm
    rw [ha,ht]
    rfl
  | succ m ih =>
    have hz := h 0 (by simp)
    obtain ⟨t,rfl⟩ := insert_of_zero 0 t hz
    refine ((bar G).cell_glue 0 t a).trans ?_
    apply ih
    intro i hi
    rw [←insert_other 0 t i]
    apply h
    rw [Fin.succAbove_zero,←Fin.succ_last]
    exact fun e => hi (Fin.succ_injective _ e)

/-- Adjoin a final frame equal to the identity and move all weight to it. -/
def cone (t : S m) (M : IX m → G) : C(I,(bar G).Space) :=
  ⟨fun u => (bar G).cell (weights t u) (ratios (append M)),
   ((bar G).cell_continuous _).comp
     (((weights_cont m).comp (continuous_const.prodMk continuous_id)).prodMk continuous_const)⟩

omit [FiniteDirect.Regularity] in
lemma cone_zero (t : S m) (M : IX m → G) :
    cone t M 0 = (bar G).cell t (ratios M) := by
  change (bar G).cell (weights t 0) (ratios (append M)) = _
  rw [weights_zero]
  refine ((bar G).cell_glue _ _ _).trans ?_
  apply congrArg ((bar G).cell t)
  change ratios (append M ∘ (Fin.last (m+1)).succAbove) = _
  rw [Fin.succAbove_last]
  exact congrArg ratios (funext fun i => append_first M i)

omit [FiniteDirect.Regularity] in
lemma cone_one (t : S m) (M : IX m → G) :
    cone t M 1 = (bar G).point (neutral G 0) := by
  apply only_last (weights t 1) (ratios (append M))
  intro i hi
  cases i using Fin.lastCases with
  | last => exact False.elim (hi rfl)
  | cast j => simp

omit [FiniteDirect.Regularity] in
lemma cone_face (M : IX (m+1) → G) (i : IX (m+1)) (t : S m) :
    cone (insert i t) M = cone t (M ∘ i.succAbove) := by
  apply ContinuousMap.ext
  intro u
  change (bar G).cell (weights (insert i t) u) (ratios (append M)) = _
  rw [weights_face]
  refine ((bar G).cell_glue _ _ _).trans ?_
  change (bar G).cell (weights t u) (ratios (append M ∘ i.castSucc.succAbove)) = _
  rw [face_append]
  rfl

omit [FiniteDirect.Regularity] in
lemma append_cont : Continuous (append (G := G) (m := m)) := by
  apply continuous_pi
  intro i
  cases i using Fin.lastCases with
  | last => simp only [append_last]; exact continuous_const
  | cast j => simp only [append_first]; exact continuous_apply _

variable [IsTopologicalGroup G]

omit [FiniteDirect.Regularity] in
lemma ratios_cont : Continuous (ratios (G := G) (m := m)) := by
  apply Continuous.subtype_mk
  exact continuous_pi fun i => continuous_pi fun j =>
    (continuous_apply j).mul (continuous_apply i).inv

omit [FiniteDirect.Regularity] in
lemma cone_cont : Continuous (fun p : S m × (IX m → G) => cone p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact ((bar G).cell_continuous _).comp
    (((weights_cont m).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      ((ratios_cont.comp append_cont).comp (continuous_snd.comp continuous_fst)))

end FiniteOrderTools.FiniteGerms.LiftFrame
