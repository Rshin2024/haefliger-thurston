import FiniteCritical.ComponentSource
import Mathlib.Tactic.FinCases

/-!
# The two triangles of the square

The coordinate projections are induced by the vertex lists 001 and
011. The diagonal faces agree, including the right normalization.
-/

noncomputable section
namespace Critical.Component

open Equiv
open scoped unitInterval

namespace Square

def first : Fin 3 → Fin 2 := ![0,0,1]
def second : Fin 3 → Fin 2 := ![0,1,1]

def triangle (x : Point 2) : I × I :=
  (clock (stdSimplex.map first x),clock (stdSimplex.map second x))

theorem continuous_triangle : Continuous triangle :=
  (clock.continuous.comp (stdSimplex.continuous_map first)).prodMk
    (clock.continuous.comp (stdSimplex.continuous_map second))

theorem const_zero (x : Point 1) : clock (stdSimplex.map (fun _ => (0:Fin 2)) x) = 0 := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ (fun _ : Fin 2 => (0:Fin 2)) x.val 1 = 0
  simp [FunOnFinite.linearMap_apply_apply]

theorem const_one (x : Point 1) : clock (stdSimplex.map (fun _ => (1:Fin 2)) x) = 1 := by
  apply Subtype.ext
  change FunOnFinite.linearMap ℝ ℝ (fun _ : Fin 2 => (1:Fin 2)) x.val 1 = 1
  simpa [FunOnFinite.linearMap_apply_apply] using x.property.2

def insert (i : Fin 3) (x : Point 1) : Point 2 := stdSimplex.map i.succAbove x

theorem face0 (x : Point 1) : triangle (insert 0 x) = (clock x,1) := by
  have e : first ∘ (0:Fin 3).succAbove = id := by funext i; fin_cases i <;> rfl
  have d : second ∘ (0:Fin 3).succAbove = fun _ => 1 := by funext i; fin_cases i <;> rfl
  simp only [triangle,insert,stdSimplex.map_comp_apply,e,d,stdSimplex.map_id_apply,const_one]

theorem face1 (x : Point 1) : triangle (insert 1 x) = (clock x,clock x) := by
  have e : first ∘ (1:Fin 3).succAbove = id := by funext i; fin_cases i <;> rfl
  have d : second ∘ (1:Fin 3).succAbove = id := by funext i; fin_cases i <;> rfl
  simp only [triangle,insert,stdSimplex.map_comp_apply,e,d,stdSimplex.map_id_apply]

theorem face2 (x : Point 1) : triangle (insert 2 x) = (0,clock x) := by
  have e : first ∘ (2:Fin 3).succAbove = fun _ => 0 := by funext i; fin_cases i <;> rfl
  have d : second ∘ (2:Fin 3).succAbove = id := by funext i; fin_cases i <;> rfl
  simp only [triangle,insert,stdSimplex.map_comp_apply,e,d,stdSimplex.map_id_apply,const_zero]

end Square

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {r : ℕ} {H : I × I → Perm E}

def upper (h : Family r H) : Plot E r 2 :=
  Plot.normalize (H ∘ Square.triangle) (h.precomp Square.continuous_triangle)

theorem upper_face (h : Family r H) (i : Fin 3) (x : Point 1) :
    ((upper h).face i).val x = H (Square.triangle (Square.insert i x)) *
      (H (Square.triangle (Square.insert i (origin 1))))⁻¹ := by
  simp [upper,Plot.face,Plot.pull,Plot.normalize,Square.insert,mul_assoc]

theorem upper_zero (h : Family r H) (x : Point 1) :
    ((upper h).face 0).val x = H (clock x,1) * (H (0,1))⁻¹ := by
  rw [upper_face,Square.face0,Square.face0]
  rfl

theorem upper_one (h : Family r H) (x : Point 1) :
    ((upper h).face 1).val x = H (clock x,clock x) * (H (0,0))⁻¹ := by
  rw [upper_face,Square.face1,Square.face1]
  rfl

theorem upper_two (h : Family r H) (x : Point 1) :
    ((upper h).face 2).val x = H (0,clock x) * (H (0,0))⁻¹ := by
  rw [upper_face,Square.face2,Square.face2]
  rfl

variable {M : Type*} [AddCommGroup M] {f : Plot E r 1 → M}

/-- The relation imposed by boundaries of two-simplices. -/
def TriangleLaw (f : Plot E r 1 → M) : Prop :=
  ∀ z : Plot E r 2, f (z.face 0) - f (z.face 1) + f (z.face 2) = 0

theorem TriangleLaw.mul (h : TriangleLaw f) (p q : Paths E r) :
    f (edge (p*q)) = f (edge p) + f (edge q) := by
  have a : Family r (fun x : I × I => p.val x.1 * q.val x.2) :=
    ((family p).precomp continuous_fst).mul ((family q).precomp continuous_snd)
  have h₀ : (upper a).face 0 = edge p := by
    apply Plot.ext
    intro x
    rw [upper_zero]
    simp [edge]
  have h₁ : (upper a).face 1 = edge (p*q) := by
    apply Plot.ext
    intro x
    rw [upper_one]
    simp [edge]
  have h₂ : (upper a).face 2 = edge q := by
    apply Plot.ext
    intro x
    rw [upper_two]
    simp [edge]
  have e := h (upper a)
  rw [h₀,h₁,h₂] at e
  exact sub_eq_zero.mp (by rw [← neg_eq_zero,← e]; abel)

theorem TriangleLaw.relative (h : TriangleLaw f) {p q : Paths E r} (u : Relative p q) :
    f (edge p) = f (edge q) := by
  obtain ⟨H,hH,hs,ht,ha,hb⟩ := u
  have hK := hH.precomp (continuous_swap (X:=I) (Y:=I))
  have e₀ : (upper hH).face 0 = edge (1 : Paths E r) := by
    apply Plot.ext
    intro x
    rw [upper_zero,hb,hb,mul_inv_cancel]
    rfl
  have e₂ : (upper hH).face 2 = edge q := by
    apply Plot.ext
    intro x
    rw [upper_two,hs,ha,inv_one,mul_one]
    rfl
  have c₀ : (upper hK).face 0 = edge p := by
    apply Plot.ext
    intro x
    rw [upper_zero]
    simp only [Function.comp_apply,Prod.swap_prod_mk,ht,start,inv_one,mul_one]
    rfl
  have c₂ : (upper hK).face 2 = edge (1 : Paths E r) := by
    apply Plot.ext
    intro x
    rw [upper_two]
    simp only [Function.comp_apply,Prod.swap_prod_mk,ha,inv_one,mul_one]
    rfl
  have diag : (upper hK).face 1 = (upper hH).face 1 := by
    apply Plot.ext
    intro x
    rw [upper_one,upper_one]
    rfl
  have e := h (upper hH)
  have c := h (upper hK)
  rw [e₀,e₂] at e
  rw [c₀,c₂,diag] at c
  apply sub_eq_zero.mp
  calc
    _ = (f (edge p) - f ((upper hH).face 1) + f (edge 1)) -
        (f (edge 1) - f ((upper hH).face 1) + f (edge q)) := by abel
    _ = 0 := by rw [e,c,sub_self]

end Critical.Component
