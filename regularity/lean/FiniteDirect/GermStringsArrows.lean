import FiniteDirect.Order
import FiniteDirect.GermStringsPath

/-!
# Removing the vertex coordinates in positive degrees

For k+1 arrows the source of the initial arrow and the targets of
all arrows recover the k+2 vertices continuously. Degree zero is
the object space itself.
-/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology
namespace Nerve

variable {k m : ℕ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


/-- The subspace of the product of k+1 copies of the arrow space
in which consecutive arrows are composable. -/
abbrev Sequence (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :=
  {a : Fin (k+1) → Arrow E // ∀ i : Fin k, tgt (a i.castSucc) = src (a i.succ)}

def arrows (x : Paths E (k+1)) : Sequence E k :=
  ⟨x.val.2,fun i => (x.property i.castSucc).2.trans (x.property i.succ).1.symm⟩

def ends (a : Sequence E k) : IX (k+1) → E :=
  Fin.cons (α:=fun _ => E) (src (a.val 0)) (fun i => tgt (a.val i))

lemma ends_zero (a : Sequence E k) : ends a 0 = src (a.val 0) := Fin.cons_zero _ _

lemma ends_succ (a : Sequence E k) (i : Fin (k+1)) :
    ends a i.succ = tgt (a.val i) := Fin.cons_succ _ _ _

lemma ends_cast (a : Sequence E k) (i : Fin (k+1)) :
    ends a i.castSucc = src (a.val i) := by
  cases i using Fin.cases with
  | zero => exact ends_zero _
  | succ j => exact (ends_succ a j.castSucc).trans (a.property _)

def withVertices (a : Sequence E k) : Paths E (k+1) :=
  ⟨(ends a,a.val),fun i => ⟨(ends_cast a i).symm,(ends_succ a i).symm⟩⟩

lemma vertices_arrows (x : Paths E (k+1)) : withVertices (arrows x) = x := by
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  funext i
  cases i using Fin.cases with
  | zero => exact (ends_zero (arrows x)).trans (x.property 0).1
  | succ j => exact (ends_succ (arrows x) j).trans (x.property j).2

lemma continuous_ends (k : ℕ) : Continuous (ends (E:=E) (k:=k)) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [ends_zero]
    exact continuous_src.comp ((continuous_apply _).comp continuous_subtype_val)
  | succ j =>
    simp only [ends_succ]
    exact continuous_tgt.comp ((continuous_apply _).comp continuous_subtype_val)

def onlyArrows (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    Paths E (k+1) ≃ₜ Sequence E k where
  toFun := arrows
  invFun := withVertices
  left_inv := vertices_arrows
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.snd.subtype_mk _
  continuous_invFun := ((continuous_ends k).prodMk continuous_subtype_val).subtype_mk _

def arrowsHomeo (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    Strings E (k+1) ≃ₜ Sequence E k :=
  (germHomeo E (k+1)).trans (onlyArrows E k)

lemma arrows_apply (s : Strings E (k+1)) (i : Fin (k+1)) :
    (arrowsHomeo E k s).val i = s.val.2 i.castSucc i.succ := rfl

def objectsHomeo (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Paths E 0 ≃ₜ E where
  toFun x := x.val.1 0
  invFun x := ⟨(fun _ => x,Fin.elim0),fun i => Fin.elim0 i⟩
  left_inv x := by
    apply Subtype.ext
    refine Prod.ext ?_ (funext fun i => Fin.elim0 i)
    funext i
    exact congrArg x.val.1 (show (0 : IX 0) = i from Fin.ext (by omega))
  right_inv _ := rfl
  continuous_toFun := (continuous_apply _).comp continuous_subtype_val.fst
  continuous_invFun := ((continuous_pi fun _ => continuous_id).prodMk
    continuous_const).subtype_mk _

def objects (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Strings E 0 ≃ₜ E := (germHomeo E 0).trans (objectsHomeo E)

lemma objects_apply (s : Strings E 0) : objects E s = s.val.1 0 := rfl

end Nerve
end FiniteOrderTools.FiniteGerms
