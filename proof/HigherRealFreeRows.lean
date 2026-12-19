import HigherRealSystemModule

/-!
# One horizontal contraction for all specializations

The universal coefficient in direction κ is the ordinary direction
marker with no other factors. Its image under evaluation at y is
the tuple supported at κ with value y.
-/

noncomputable section
namespace HaefligerThurston.Pinned.Universal
open Module Pack Natural
open scoped TensorProduct

variable {R J : Type} [Fintype J] [DecidableEq R] [DecidableEq J] [Fintype R]

lemma right_make (h : Symbol R J) (κ : Direction R J) :
    right h (make κ 1) = make κ h := by
  apply get_injective
  intro ν
  rw [get_right,get_make,get_make]
  split
  · rw [System.eval_one]
  · rw [map_zero]

lemma right_one : right (R:=R) (J:=J) 1 = 1 := by
  apply LinearMap.ext
  intro v
  apply get_injective
  intro κ
  rw [get_right,regular_eval,End.one_apply]

lemma right_comp (p q : Symbol R J) :
    right ((regular R J).eval p q) = (right p).comp (right q) := by
  apply LinearMap.ext
  intro v
  apply get_injective
  intro κ
  rw [LinearMap.comp_apply,get_right,get_right,get_right,System.compose]

def source (R J : Type) [Fintype J] [DecidableEq R] [DecidableEq J] [Fintype R] :
    Source (Direction R J) (Symbol R J) (Coefficients R J) where
  gen κ := make κ 1
  read := get
  eval := right
  seed v := by simp only [right_make,make_get]
  unit i j := by rw [get_make];split <;> simp [right_one]
  assoc i p v := by rw [get_right,right_comp]

lemma source_compatible : Compatible (Positive R ℚ) (source R J).self := right_lie

namespace System
variable {Y : Type} [AddCommGroup Y] [Module ℚ Y] (W : System R J Y)

def target : Target (source R J) Y W.Fiber where
  read κ := (LinearMap.proj κ).comp W.unpack.toLinearMap
  eval := W.evalMap
  seed v := by
    apply W.unpack.injective
    rw [map_sum]
    exact W.spanning _
  assoc κ y v := by
    apply LinearMap.ext
    intro u
    apply W.unpack.injective
    funext j
    change W.eval (W.eval y (get κ v)) (get j u) =
      W.eval y (get j (right (get κ v) u))
    rw [get_right,W.compose]

lemma compatible : Compatible (Positive R ℚ) W.target := W.evalMap_lie

lemma run_pair (F : Program (Positive R ℚ) (Direction R J) (Coefficients R J))
    (a : CE.E ℚ (Positive R ℚ)) (v : W.Fiber) :
    Natural.run W.target F (a ⊗ₜ[ℚ] v) =
      ∑ κ, transfer _ (W.evalMap (W.unpack v κ)) (F κ a) := Natural.run_pair _ _ _ _

end System

abbrev Table (R J : Type) [Fintype J] [DecidableEq R] [Fintype R] :=
  Program (Positive R ℚ) (Direction R J) (Coefficients R J)

def Works (F : Table R J) : Prop :=
  Raises F ∧ ∀ {Y : Type} [AddCommGroup Y] [Module ℚ Y] (W : System R J Y)
    (i : ℕ), Fintype.card J + i < Fintype.card R → Contracts (run W.target F) i

theorem horizontal_exists (R J : Type) [Fintype J] [DecidableEq R] [DecidableEq J] [Fintype R] :
    ∃ F : Table R J, Works F := by
  obtain ⟨F,hr,hc⟩ := program (source R J) (Fintype.card R - Fintype.card J)
    (L:=Positive R ℚ) (fun i hi => Universal.exact (by omega)) source_compatible
  refine ⟨F,hr,?_⟩
  intro Y _ _ W i hi
  exact specialize _ F W.target W.compatible i (hc i (by omega))

theorem horizontal_fill {Y : Type} [AddCommGroup Y] [Module ℚ Y] (W : System R J Y)
    {i : ℕ} (h : Fintype.card J + i < Fintype.card R) :
    CE.cycles ℚ (Positive R ℚ) W.Fiber i ≤ CE.boundaries ℚ (Positive R ℚ) W.Fiber i := by
  obtain ⟨F,hr,hc⟩ := horizontal_exists R J
  intro v hv
  refine ⟨run W.target F v,run_grade W.target F hr hv.1,?_⟩
  have e := hc W i h v hv.1
  rw [LinearMap.mem_ker.mp hv.2,map_zero,add_zero] at e
  exact e

end HaefligerThurston.Pinned.Universal
