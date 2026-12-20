import JetIdeal

/-! Support ideals on families of coefficients. All operations are
pointwise in the extra parameter. No differentiability in that parameter
is imposed. -/
noncomputable section
namespace HaefligerThurston.Jets
variable {A ι P : Type} [CommRing A] [Algebra ℚ A] [DecidableEq ι]

def derivs (P : Type) (d : Derivation ℚ A A) : Derivation ℚ (P → A) (P → A) :=
  Derivation.mk' (LinearMap.pi (fun t : P => d.toLinearMap.comp (LinearMap.proj t)))
    (by intro x y;funext t;exact Derivation.leibniz d (x t) (y t))

def family (P : Type) (B : Chart ι A) : Chart ι (P → A) where
  coord i := fun _ => B.coord i
  d i := derivs _ (B.d i)
  commute i j f := by funext t;exact B.commute i j (f t)
  onCoord i j := by
    funext t
    change B.d i (B.coord j) = _
    rw [B.onCoord]
    split <;> rfl

def fiberIdeal (I : P → Ideal A) : Ideal (P → A) where
  carrier := {f | ∀ t, f t ∈ I t}
  zero_mem' := fun t => (I t).zero_mem
  add_mem' := fun h k t => (I t).add_mem (h t) (k t)
  smul_mem' := fun a _ hx t => (I t).mul_mem_left (a t) (hx t)

lemma fiber_stable {B : Chart ι A} {I : P → Ideal A}
    (h : ∀ t, Stable B (I t)) : Stable (family P B) (fiberIdeal I) :=
  fun i _ hf t => h t i _ (hf t)

def fiber_plateau {I K : P → Ideal A} (p : ∀ t, Plateau (I t) (K t)) :
    Plateau (fiberIdeal I) (fiberIdeal K) where
  u t := (p t).u
  outer t := (p t).outer
  inner f hf := by funext t;exact (p t).inner _ (hf t)

end HaefligerThurston.Jets

namespace HaefligerThurston.Smooth
open HaefligerThurston.Jets
open Metric Filter Topology
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def ideal (ι : Type) [Fintype ι] (r : ℝ) : Ideal (Fun ι) where
  carrier := {f | ∀ x, r < dist x 0 → value x f = 0}
  zero_mem' := fun _ _ => map_zero _
  add_mem' := by
    intro f g hf hg x hx
    rw [map_add,hf _ hx,hg _ hx,add_zero]
  smul_mem' := by
    intro a f hf x hx
    rw [smul_eq_mul,map_mul,hf _ hx,mul_zero]

lemma stable (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℝ) :
    Stable (chart ι) (ideal ι r) := by
  intro i f hf x hx
  let X := fun _ : ι => f
  have e : X ∈ onBall ι r := fun _ t ht => hf t ht
  exact partial_zero e i i hx

def plateau (ι : Type) [Fintype ι] {r R : ℝ} (hr : 0 < r) (h : r < R) :
    Plateau (ideal ι r) (ideal ι R) where
  u := strip hr h
  outer := fun _ hx => strip_zero _ _ hx.le
  inner f hf := by
    apply Subtype.ext
    funext x
    change value x (strip hr h * f) = value x f
    rw [map_mul]
    by_cases hx : dist x 0 ≤ r
    · rw [strip_one hr h hx,one_mul]
    · rw [hf _ (lt_of_not_ge hx),mul_zero]

end HaefligerThurston.Smooth
