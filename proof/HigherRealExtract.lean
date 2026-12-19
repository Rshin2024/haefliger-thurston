import HigherRealSpecialize

/-! Lie differentiation in a coefficient direction tuple is the sum
of the transport action and the negative Jacobian acting on the
corresponding direction. The formula is valid in every Weyl system. -/

noncomputable section
namespace HaefligerThurston.Pinned.Universal
open Module MvPolynomial Laurent Pack

variable {R J Y : Type} [Fintype J] [DecidableEq R] [DecidableEq J]
    [AddCommGroup Y] [Module ℚ Y] [Fintype R]

abbrev Directions (R J Y : Type) := Direction R J → Y

def get (κ : Direction R J) : Coefficients R J →ₗ[ℚ] Symbol R J :=
  (component (tau R J) κ).restrictScalars ℚ

def make (κ : Direction R J) : Symbol R J →ₗ[ℚ] Coefficients R J :=
  (bare (tau R J) κ).restrictScalars ℚ

lemma get_make (κ ν : Direction R J) (p : Symbol R J) :
    get κ (make ν p) = if κ=ν then p else 0 := by
  let _ := domain R J
  let _ := characteristic R J
  exact component_bare (tau R J) κ ν p

lemma make_get (v : Coefficients R J) : ∑ κ, make κ (get κ v) = v := by
  let _ := domain R J
  let _ := characteristic R J
  exact reconstruct (tau R J) v

lemma get_injective (v w : Coefficients R J) (h : ∀ κ, get κ v = get κ w) : v=w := by
  rw [←make_get v,←make_get w]
  exact Finset.sum_congr rfl fun κ _ => congrArg _ (h κ)

namespace System
variable (W : System R J Y)

def extract : Y →ₗ[ℚ] Coefficients R J →ₗ[ℚ] Directions R J Y :=
  LinearMap.mk₂ ℚ (fun y u κ => W.eval y (get κ u))
    (fun _ _ _ => by funext κ;simp)
    (fun _ _ _ => by funext κ;simp)
    (fun _ _ _ => by funext κ;simp)
    (fun _ _ _ => by funext κ;simp)

lemma extract_apply (y : Y) (v : Coefficients R J) (κ : Direction R J) :
    W.extract y v κ = W.eval y (get κ v) := rfl

lemma extract_make (y : Y) (κ : Direction R J) (p : Symbol R J) :
    W.extract y (make κ p) = Pi.single κ (W.eval y p) := by
  funext ν
  rw [extract_apply,get_make,Pi.single_apply]
  split <;> simp_all

def inCell (c : Option J) (f : Positive R ℚ) (v : Directions R J Y) (κ : Direction R J) :=
  (∑ a, W.poly c (f.val a) (W.D (c,a) (v κ))) -
    ∑ b, W.poly c (pderiv (some b) (f.val (κ c))) (v (Function.update κ c b))

def lie (f : Positive R ℚ) (v : Directions R J Y) (κ : Direction R J) :=
  ∑ c : Option J, W.inCell c f v κ

lemma extract_cell (c : Option J) (f : Positive R ℚ) (v : Coefficients R J) (y : Y)
    (κ : Direction R J) :
    W.eval y (Pack.read κ (A:=Scalars R J)
      (form (tau R J) c (letter R J f).val (forget (tau R J) v))) =
      W.inCell c f (W.extract y v) κ := by
  let _ := domain R J
  let _ := characteristic R J
  rw [form_apply,map_sub,map_sum,map_sum,map_sub,map_sum,map_sum,inCell]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [letter,Positive.letter_apply,evaluate_space,evaluate_symbol]
    rfl
  · rw [Finset.sum_eq_single (κ c)]
    · rw [map_sum,map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [letter,Positive.letter_apply,Positive.substitute_partial,evaluate_space,
        component_direction,ite_eq_left rfl]
      rfl
    · intro a _ ha
      rw [map_sum,map_sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [letter,Positive.letter_apply,Positive.substitute_partial,evaluate_space,
        component_direction,ite_eq_right ha.symm,map_zero,map_zero]
    · simp

lemma extract_lie (f : Positive R ℚ) (v : Coefficients R J) (y : Y) :
    W.extract y ⁅f,v⁆ = W.lie f (W.extract y v) := by
  funext κ
  change W.eval y (Pack.read κ (A:=Scalars R J)
      (forget (tau R J) ⁅letter R J f,v⁆)) = _
  rw [forget_lie,map_sum,map_sum,lie]
  exact Finset.sum_congr rfl fun c _ => W.extract_cell c f v y κ

end System
end HaefligerThurston.Pinned.Universal
