import FiniteDirect.LocalTriangles
import FiniteDirect.PathContraction

/-! Global cocycles automatically have compatible constant conjugations. -/
noncomputable section
namespace FiniteOrderTools.Local
open FiniteOrderTools.Summation
open Filter Topology

variable {G A : Type} [Group G] [AddCommGroup A]
namespace Cocycle
variable (C : Cocycle G A)

theorem conjugate (t x y : G) :
    C.c (t*x*t⁻¹) (t*y*t⁻¹) - C.c x y =
      (C.c t (x*y) - C.c (t*(x*y)*t⁻¹) t) -
      (C.c t x - C.c (t*x*t⁻¹) t) - (C.c t y - C.c (t*y*t⁻¹) t) := by
  have h := C.law t x y
  have i := C.law (t*x*t⁻¹) t y
  have j := C.law (t*x*t⁻¹) (t*y*t⁻¹) t
  rw [inv_mul_cancel_right] at i
  rw [inv_mul_cancel_right,show t*x*t⁻¹*(t*y*t⁻¹) = t*(x*y)*t⁻¹ by group] at j
  have e : C.c (t*x*t⁻¹) (t*y*t⁻¹) =
      C.c (t*y*t⁻¹) t + C.c (t*x*t⁻¹) (t*y) - C.c (t*(x*y)*t⁻¹) t :=
    eq_sub_of_add_eq j
  have h₂ : C.c (t*x*t⁻¹) (t*y) =
       C.c (t*x*t⁻¹) t + C.c (t*x) y - C.c t y := by rw [i];abel
  have h₁ : C.c (t*x) y = C.c x y + C.c t (x*y) - C.c t x := by rw [←h];abel
  rw [e,h₂,h₁]
  abel

theorem small (D : Scale G) : D.Chart C.c where
  left := C.left
  right := C.right
  assoc _ := ⟨0,fun x _ y _ z _ => C.law x y z⟩
end Cocycle

namespace Scale
variable (D : Scale G)
def constants : Set (MulAut D.K) :=
  {T | ∃ t : G, ∀ x : D.K, (T x).val = Germ.map (fun y => t*y*t⁻¹) x.val}

theorem constant_prism (C : Cocycle G A) (T : MulAut D.K) (h : T ∈ D.constants) :
    Nonempty (Prism C.c T) := by
  obtain ⟨t,ht⟩ := h
  exact ⟨⟨fun y => t*y*t⁻¹,fun y => C.c t y - C.c (t*y*t⁻¹) t,
    ht,fun _ => ⟨0, fun x _ y _ => C.conjugate t x y⟩⟩⟩

end Scale
end FiniteOrderTools.Local
