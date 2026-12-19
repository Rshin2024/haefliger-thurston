import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Integral unnormalized chains on systems with arbitrary vertex restrictions

The only extra structure beyond a simplicial set is the availability of
restriction along *all* finite vertex maps. In the applications these
restrictions are affine pullbacks, including maps repeating vertices.
-/
noncomputable section
namespace HaefligerThurston.Strip
open Finsupp

abbrev V (n : ℕ) := Fin (n+1)

structure Obj where
  simplex : ℕ → Type
  pull : ∀ {j k : ℕ}, (V j → V k) → simplex k → simplex j
  pull_id : ∀ {k : ℕ} (x : simplex k), pull id x = x
  pull_comp : ∀ {i j k : ℕ} (u : V j → V k) (v : V i → V j) (x : simplex k),
    pull v (pull u x) = pull (u ∘ v) x

variable {i j k : ℕ} {X Y Z : Obj}

namespace Obj

def Reduced (X : Obj) := ∃ b : X.simplex 0, ∀ x, x = b

def base (X : Obj) (b : X.simplex 0) (k : ℕ) := X.pull (fun _ : V k => 0) b

lemma pull_base (b : X.simplex 0) (u : V j → V k) :
    X.pull u (X.base b k) = X.base b j := X.pull_comp _ _ _

def prod (X Y : Obj) : Obj where
  simplex k := X.simplex k × Y.simplex k
  pull u p := (X.pull u p.1,Y.pull u p.2)
  pull_id _ := Prod.ext (X.pull_id _) (Y.pull_id _)
  pull_comp _ _ _ := Prod.ext (X.pull_comp _ _ _) (Y.pull_comp _ _ _)

def pi {α : Type} (F : α → Obj) : Obj where
  simplex k := ∀ a, (F a).simplex k
  pull u x a := (F a).pull u (x a)
  pull_id x := funext fun a => (F a).pull_id (x a)
  pull_comp u v x := funext fun a => (F a).pull_comp u v (x a)

def tuples (α : Type) : Obj where
  simplex k := V k → α
  pull u x := x ∘ u
  pull_id _ := rfl
  pull_comp _ _ _ := rfl

abbrev Ch (X : Obj) (k : ℕ) := X.simplex k →₀ ℤ

def gen (X : Obj) (x : X.simplex k) : X.Ch k := single x 1

def face (X : Obj) (r : Fin (k+2)) (x : X.simplex (k+1)) := X.pull r.succAbove x

def d (X : Obj) (k : ℕ) : X.Ch (k+1) →ₗ[ℤ] X.Ch k :=
  linearCombination ℤ fun x => ∑ r : Fin (k+2), (-1:ℤ)^r.val • X.gen (X.face r x)

lemma d_gen (X : Obj) (x : X.simplex (k+1)) :
    X.d k (X.gen x) = ∑ r : Fin (k+2), (-1:ℤ)^r.val • X.gen (X.face r x) := by
  rw [d,gen,linearCombination_single,one_smul]

lemma expand (z : X.Ch k) : z = ∑ x ∈ z.support, z x • X.gen x := by
  simp only [gen,smul_single,smul_eq_mul,mul_one]
  exact z.sum_single.symm

lemma on_support {A : Type} [AddCommGroup A] (f g : X.Ch k →ₗ[ℤ] A) (z : X.Ch k)
    (h : ∀ x ∈ z.support, f (X.gen x) = g (X.gen x)) : f z = g z := by
  rw [expand z,map_sum,map_sum]
  exact Finset.sum_congr rfl fun x hx => by rw [map_zsmul,map_zsmul,h x hx]

end Obj

/-- Vanishing of positive homology through degree N, with finite integral fillers. -/
def Acyclic (X : Obj) (N : ℕ) : Prop :=
  ∀ p : ℕ, p+1 ≤ N → ∀ z : X.Ch (p+1), X.d p z = 0 →
    ∃ w : X.Ch (p+2), X.d (p+1) w = z

structure Map (X Y : Obj) where
  app : ∀ {k : ℕ}, X.simplex k → Y.simplex k
  natural : ∀ {j k : ℕ} (u : V j → V k) (x : X.simplex k),
    app (X.pull u x) = Y.pull u (app x)

namespace Map

def comp (g : Map Y Z) (f : Map X Y) : Map X Z where
  app x := g.app (f.app x)
  natural u x := by rw [f.natural,g.natural]

def ident (X : Obj) : Map X X where
  app := id
  natural _ _ := rfl

def constant (X : Obj) (b : Y.simplex 0) : Map X Y where
  app {k} _ := Y.base b k
  natural u _ := (Obj.pull_base b u).symm

def push (f : Map X Y) (k : ℕ) : X.Ch k →ₗ[ℤ] Y.Ch k :=
  linearCombination ℤ fun x => Y.gen (f.app x)

lemma push_gen (f : Map X Y) (x : X.simplex k) :
    f.push k (X.gen x) = Y.gen (f.app x) := by
  rw [push,Obj.gen,linearCombination_single,one_smul]

lemma d_push (f : Map X Y) (z : X.Ch (k+1)) :
    Y.d k (f.push (k+1) z) = f.push k (X.d k z) := by
  apply Obj.on_support ((Y.d k).comp (f.push (k+1))) ((f.push k).comp (X.d k)) z
  intro x _
  simp only [LinearMap.comp_apply,push_gen,Obj.d_gen,map_sum,map_zsmul,Obj.face,f.natural]

lemma push_comp (g : Map Y Z) (f : Map X Y) (z : X.Ch k) :
    (g.comp f).push k z = g.push k (f.push k z) := by
  apply Obj.on_support _ ((g.push k).comp (f.push k)) z
  intro x _
  rw [LinearMap.comp_apply,push_gen,push_gen,push_gen]
  rfl

end Map

theorem Acyclic.retract {N : ℕ} (h : Acyclic Y N) (f : Map X Y) (g : Map Y X)
    (e : ∀ k (x : X.simplex k), g.app (f.app x) = x) : Acyclic X N := by
  intro p hp z hz
  obtain ⟨w,hw⟩ := h p hp _ (by rw [Map.d_push,hz,map_zero] :
    Y.d p (f.push _ z) = 0)
  refine ⟨g.push _ w,?_⟩
  rw [Map.d_push,hw]
  apply Obj.on_support ((g.push _).comp (f.push _)) LinearMap.id z
  intro x _
  rw [LinearMap.comp_apply,Map.push_gen,Map.push_gen,e,LinearMap.id_apply]

end HaefligerThurston.Strip
