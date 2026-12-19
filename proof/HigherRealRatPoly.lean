import HigherRealBarTorsion

/-!
# Polynomial coefficient functions

For finite-dimensional rational vector spaces a scalar polynomial is
obtained from linear forms and constants by addition and multiplication.
Using this presentation keeps the coefficient modules intrinsic, so
that linear changes of coordinates and pullbacks act directly.
-/

noncomputable section
namespace HaefligerThurston.RationalCE

variable {U V W L : Type}
  [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W] [LieRing L] [LieAlgebra ℚ L]

inductive Poly : (V → ℚ) → Prop where
  | const (c : ℚ) : Poly (fun _ => c)
  | lin (l : V →ₗ[ℚ] ℚ) : Poly l
  | add {f g : V → ℚ} : Poly f → Poly g → Poly (fun x => f x + g x)
  | mul {f g : V → ℚ} : Poly f → Poly g → Poly (fun x => f x * g x)

def IsMap (u : U → V) := ∀ l : V →ₗ[ℚ] ℚ, Poly (fun x => l (u x))

namespace Poly

lemma neg {f : V → ℚ} (h : Poly f) : Poly (fun x => -f x) := by
  simpa only [neg_one_mul] using (Poly.const (-1)).mul h

lemma sub {f g : V → ℚ} (h : Poly f) (k : Poly g) : Poly (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

lemma pow {f : V → ℚ} (h : Poly f) (n : ℕ) : Poly (fun x => f x ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul h

lemma sum {ι : Type} (s : Finset ι) {f : ι → V → ℚ} (h : ∀ i ∈ s, Poly (f i)) :
    Poly (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih (fun i hi => h _ (Finset.mem_insert_of_mem hi)))

lemma comp {f : V → ℚ} {u : U → V} (h : Poly f) (k : IsMap u) :
    Poly (fun x => f (u x)) := by
  induction h with
  | const => exact const _
  | lin => exact k _
  | add _ _ i j => exact i.add j
  | mul _ _ i j => exact i.mul j

end Poly

namespace IsMap

lemma lin (u : U →ₗ[ℚ] V) : IsMap u := fun l => Poly.lin (l.comp u)
lemma id : IsMap (fun x : V => x) := lin LinearMap.id
lemma const (v : V) : IsMap (fun _ : U => v) := fun _ => Poly.const _

lemma add {f g : U → V} (h : IsMap f) (k : IsMap g) : IsMap (fun x => f x + g x) := by
  intro l; simp only [map_add]; exact (h l).add (k l)

lemma neg {f : U → V} (h : IsMap f) : IsMap (fun x => -f x) := by
  intro l; simp only [map_neg]; exact (h l).neg

lemma sub {f g : U → V} (h : IsMap f) (k : IsMap g) : IsMap (fun x => f x - g x) := by
  intro l; simp only [map_sub]; exact (h l).sub (k l)

lemma smul {f : U → V} {c : U → ℚ} (h : IsMap f) (k : Poly c) : IsMap (fun x => c x • f x) := by
  intro l; simp only [map_smul, smul_eq_mul]; exact k.mul (h l)

lemma comp {f : V → W} {u : U → V} (h : IsMap f) (k : IsMap u) :
    IsMap (fun x => f (u x)) := fun l => (h l).comp k

lemma bilinear [FiniteDimensional ℚ V] (B : V →ₗ[ℚ] V →ₗ[ℚ] W)
    {f g : U → V} (h : IsMap f) (k : IsMap g) :
    IsMap (fun x => B (f x) (g x)) := by
  let b := Module.finBasis ℚ V
  intro l
  have he (x : U) : l (B (f x) (g x)) =
      ∑ i, b.coord i (f x) * l (B (b i) (g x)) := by
    conv_lhs => rw [← b.sum_repr (f x)]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
      Module.Basis.coord_apply]
  simp only [he]
  exact Poly.sum _ (fun i _ => (h _).mul (k (l.comp (B (b i)))))

lemma bracket [FiniteDimensional ℚ L] {f g : U → L} (h : IsMap f) (k : IsMap g) :
    IsMap (fun x => ⁅f x,g x⁆) := by
  let B := LinearMap.mk₂ ℚ (fun x y : L => ⁅x,y⁆) add_lie (fun c x y => smul_lie c x y)
    lie_add (fun c x y => lie_smul c x y)
  exact bilinear B h k

open Hopf
variable [FiniteDimensional ℚ L] {f g : U → L}

lemma term (h : IsMap f) (k : IsMap g) (t : Term) :
    IsMap (fun x => t.eval (f x) (g x)) := by
  induction t with
  | first => exact h
  | second => exact k
  | bracket _ _ i j => exact i.bracket j

lemma correction (h : IsMap f) (k : IsMap g) (ts : Terms) :
    IsMap (fun x => Hopf.correction (f x) (g x) ts) := by
  induction ts with
  | nil => exact const _
  | cons u ts ih =>
    obtain ⟨c,v,w⟩ := u
    exact (((h.term k v).bracket (h.term k w)).smul (Poly.const c)).add ih

lemma law (h : IsMap f) (k : IsMap g) (ts : Terms) :
    IsMap (fun x => Hopf.law ts (f x) (g x)) := (h.add k).add (h.correction k _)

end IsMap

def P (V : Type) [AddCommGroup V] [Module ℚ V] : Submodule ℚ (V → ℚ) where
  carrier := {f | Poly f}
  zero_mem' := Poly.const 0
  add_mem' := fun hf hg => Poly.add hf hg
  smul_mem' := fun c _ hf => (Poly.const c).mul hf

lemma regular (f : P V) : Poly f.val := f.property

def change {u : U → V} (h : IsMap u) : P V →ₗ[ℚ] P U where
  toFun f := ⟨_,(regular f).comp h⟩
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def constant (V : Type) [AddCommGroup V] [Module ℚ V] : ℚ →ₗ[ℚ] P V where
  toFun c := ⟨_,Poly.const c⟩
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def atPoint (v : V) : P V →ₗ[ℚ] ℚ where
  toFun f := f.val v
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

@[ext] lemma P_ext {f g : P V} (h : ∀ v, f.val v = g.val v) : f = g :=
  Subtype.ext (funext h)

end HaefligerThurston.RationalCE
