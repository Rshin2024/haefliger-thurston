import FiniteDirect.Order
import FiniteDirect.LiftFrameMove
import FiniteDirect.LiftFrameSquare

/-!
# The identity edge of the fat realization

It is a loop at the vertex. Coning it again with constant unit frames
gives a square with three copies of this loop and one constant edge.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.LiftFrame
open scoped Topology unitInterval
open Hur ReadCut

variable {G : Type} [Group G] [TopologicalSpace G]

def singleton : S 0 := stdSimplex.vertex 0

omit [FiniteDirect.Regularity] in
lemma singleton_eq (w : S 0) : w = singleton := by
  let _ : Unique (Fin (0+1)) := ⟨⟨0⟩,by intro i; apply Fin.ext; change i.val = 0; omega⟩
  exact Subtype.ext (funext fun i => (stdSimplex.eq_one_of_unique w i).trans
    (stdSimplex.eq_one_of_unique singleton i).symm)

omit [FiniteDirect.Regularity] in
private lemma singleton_end : weights singleton 1 = insert 0 singleton := by
  have h : (weights singleton 1).val 0 = 0 := by
    change (weights singleton 1).val (0 : IX 0).castSucc = 0
    rw [weights_first]
    simp
  obtain ⟨w,e⟩ := insert_of_zero 0 _ h
  exact e.symm.trans (congrArg (insert 0) (singleton_eq w))

omit [FiniteDirect.Regularity] in
lemma append_unit (G : Type) [Group G] (m : ℕ) :
    append (fun _ : IX m => (1:G)) = fun _ => 1 := by
  funext i
  cases i using Fin.lastCases with
  | last => exact append_last _
  | cast j => exact append_first _ _

omit [FiniteDirect.Regularity] in
lemma ratios_unit (G : Type) [Group G] (m : ℕ) :
    ratios (fun _ : IX m => (1:G)) = neutral G m := by
  apply Subtype.ext
  funext i j
  exact mul_inv_cancel (1:G)

def unitLoop (G : Type) [Group G] [TopologicalSpace G] :
    Path ((bar G).point (neutral G 0)) ((bar G).point (neutral G 0)) where
  toContinuousMap := cone singleton (fun _ => 1)
  source' := (cone_zero singleton _).trans
    (congrArg ((bar G).cell singleton) (ratios_unit G 0))
  target' := cone_one singleton _

omit [FiniteDirect.Regularity] in
lemma cone_terminal {n : ℕ} {z : BGL n} (F : Frame z)
    (hz : z = vertex n) (h : ∀ r, active r z → F.M r = 1) :
    F.cone = (unitLoop (FiniteGerms.GL (Model n))).toContinuousMap := by
  subst z
  obtain ⟨r,hr⟩ := exists_live (bar (FiniteGerms.GL (Model n))) (vertex n)
  rw [F.cone_at hr,h r hr]
  obtain ⟨i,hi⟩ := hr
  refine (congrArg (fun c => c 1) (anchored_at (neutral (FiniteGerms.GL (Model n)) 0) hi)).trans ?_
  apply congrArg (cone singleton)
  exact funext fun _ => one_mul _

variable [IsTopologicalGroup G]

omit [FiniteDirect.Regularity] in
lemma unitLoop_null (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    (unitLoop G).Homotopic (Path.refl _) := by
  let a := fun _ : IX 1 => (1:G)
  let F := fun p : I × I => cone (weights singleton p.1) a p.2
  have c : Continuous F := by
    have h : Continuous (fun t => weights singleton t) :=
      (weights_cont 0).comp (continuous_const.prodMk continuous_id)
    have k : Continuous (fun t => cone (weights singleton t) a) :=
      cone_cont.comp (h.prodMk continuous_const)
    exact (k.comp continuous_fst).eval continuous_snd
  apply idempotent
  refine square _ _ _ F c ?_ ?_ ?_ ?_
  · intro t
    change cone (weights singleton t) a 0 =
      (bar G).cell (weights singleton t) (ratios (append (fun _ => 1)))
    rw [cone_zero,append_unit]
  · intro t
    change cone (weights singleton 0) a t = _
    rw [weights_zero,cone_face]
    rfl
  · intro t
    change cone (weights singleton 1) a t = _
    rw [singleton_end,cone_face]
    rfl
  · exact fun t => cone_one _ _

end FiniteOrderTools.FiniteGerms.LiftFrame
