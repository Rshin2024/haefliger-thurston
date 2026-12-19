import AssemblyOrder
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Scalar compression data in a common orthogonal flag basis

For one ordered path, choose an orthonormal basis adapted to its nested
subspaces. A logarithm is described by its scalar values on the axes.
We check all support, scalar-block and spread conditions in these
coordinates. The choice of the common basis itself is external.
-/

namespace HaefligerThurston.Assembly.Frame
noncomputable section
open Prism Real

variable {X D : Type} [Preorder X]

def blend (t x y : ℝ) := (1-t)*x+t*y

lemma convex {l r t x y : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (hx : l ≤ x ∧ x ≤ r) (hy : l ≤ y ∧ y ≤ r) :
    l ≤ blend t x y ∧ blend t x y ≤ r := by
  unfold blend
  obtain ⟨a,b⟩ := ht
  constructor <;> nlinarith [hx.1,hx.2,hy.1,hy.2]

lemma close {r t x y : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) (h : |x-y| ≤ r) (z : ℝ) :
    |blend t x z - blend t y z| ≤ r := by
  rw [show blend t x z - blend t y z = (1-t)*(x-y) by unfold blend; ring,
    abs_mul,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ ht.1)).trans h

lemma small_step {M x y N : ℝ} (hx : 0 ≤ x ∧ x ≤ M) (hy : 0 ≤ y ∧ y ≤ M)
    (hp : 0 < N) (h : M ≤ N) (k : ℝ) :
    |blend (k/N) x y - blend ((k+1)/N) x y| ≤ 1 := by
  rw [show blend (k/N) x y - blend ((k+1)/N) x y = (x-y)/N by
        unfold blend; field_simp; ring,abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_le]
  constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]

structure Vertex (X D : Type) where
  owner : X
  W : Set D
  log : D → ℝ

structure Flag (X D : Type) [Preorder X] where
  V : X → Set D
  nested : Monotone V
  level : X → ℝ
  steps : X → ℕ

namespace Flag

variable (F : Flag X D)

structure Ready (xs : List X) (m M : ℝ) : Prop where
  positive : 0 < m
  ordered : List.Pairwise (· ≤ ·) xs
  nonempty : ∀ x ∈ xs, (F.V x).Nonempty
  levels : ∀ x ∈ xs, m ≤ F.level x ∧ F.level x ≤ M
  count : ∀ x ∈ xs, M ≤ (F.steps x : ℝ)

structure Valid (xs : List X) (m M : ℝ) (u : Vertex X D) : Prop where
  owner : u.owner ∈ xs
  present : u.W.Nonempty
  subset : u.W ⊆ F.V u.owner
  bound : ∀ a, 0 ≤ u.log a ∧ u.log a ≤ M
  outside : ∀ a, a ∉ F.V u.owner → u.log a = 0
  scalar : ∃ t, m ≤ t ∧ ∀ a ∈ u.W, u.log a = t

structure Compatible (xs : List X) (m M r : ℝ) (u v : Vertex X D) : Prop where
  left : F.Valid xs m M u
  right : F.Valid xs m M v
  owner : u.owner ≤ v.owner
  block : u.W ⊆ v.W
  distance : ∀ a, |u.log a - v.log a| ≤ r

open scoped Classical in
def base (x : X) : Vertex X D :=
  ⟨x,F.V x,fun a => if a ∈ F.V x then F.level x else 0⟩

def push (x : X) (k : ℕ) (u : Vertex X D) : Vertex X D :=
  ⟨x,u.W,fun a => blend ((k:ℝ)/(F.steps x:ℝ)) (u.log a) ((F.base x).log a)⟩

variable {F : Flag X D} {m M r : ℝ} {xs ys : List X} {x : X} {u v : Vertex X D}

lemma Ready.sublist (h : F.Ready xs m M) (s : ys.Sublist xs) : F.Ready ys m M := by
  exact ⟨h.positive,h.ordered.sublist s,fun _ e => h.nonempty _ (s.subset e),
    fun _ e => h.levels _ (s.subset e),fun _ e => h.count _ (s.subset e)⟩

lemma Valid.widen (h : F.Valid xs m M u) (s : xs.Sublist ys) : F.Valid ys m M u :=
  ⟨s.subset h.owner,h.present,h.subset,h.bound,h.outside,h.scalar⟩

lemma Compatible.widen (h : F.Compatible xs m M r u v) (s : xs.Sublist ys) :
    F.Compatible ys m M r u v :=
  ⟨h.left.widen s,h.right.widen s,h.owner,h.block,h.distance⟩

lemma Ready.large (h : F.Ready xs m M) (hx : x ∈ xs) : 0 < (F.steps x : ℝ) :=
  h.positive.trans_le ((h.levels _ hx).1.trans ((h.levels _ hx).2.trans (h.count _ hx)))

lemma Ready.base (h : F.Ready xs m M) (hx : x ∈ xs) : F.Valid xs m M (F.base x) := by
  obtain ⟨b,c⟩ := h.levels _ hx
  refine ⟨hx,h.nonempty _ hx,Set.Subset.rfl,?_,?_,⟨F.level x,b,?_⟩⟩
  · intro a
    by_cases e : a ∈ F.V x
    · simpa [Flag.base,e] using And.intro (h.positive.le.trans b) c
    · simpa [Flag.base,e] using (h.positive.le.trans (b.trans c))
  · intro a ha
    simp only [Flag.base] at ha ⊢
    simp [ha]
  · intro a ha
    simp only [Flag.base] at ha ⊢
    simp [ha]

lemma Ready.parameter (h : F.Ready xs m M) (hx : x ∈ xs) {k : ℕ} (hk : k ≤ F.steps x) :
    0 ≤ (k:ℝ)/(F.steps x:ℝ) ∧ (k:ℝ)/(F.steps x:ℝ) ≤ 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (h.large hx).le,
    (div_le_one (h.large hx)).mpr (by exact_mod_cast hk)⟩

lemma Valid.push (hu : F.Valid xs m M u) (h : F.Ready xs m M) (hx : x ∈ xs)
    (top : ∀ z ∈ xs, z ≤ x) {k : ℕ} (hk : k ≤ F.steps x) :
    F.Valid xs m M (F.push x k u) := by
  have tv := h.parameter hx hk
  have sub := F.nested (top _ hu.owner)
  have a := h.base hx
  refine ⟨hx,hu.present,hu.subset.trans sub,fun i => convex tv (hu.bound i) (a.bound i),?_,?_⟩
  · intro i hi
    have q : i ∉ F.V x := hi
    rw [Flag.push]
    simp [blend,hu.outside i (fun v => q (sub v)),a.outside i q]
  · obtain ⟨t,ht,ut⟩ := hu.scalar
    obtain ⟨i,hi⟩ := hu.present
    have b := (hu.bound i).2
    rw [ut i hi] at b
    refine ⟨_,(convex tv ⟨ht,b⟩ (h.levels _ hx)).1,?_⟩
    intro j hj
    have q : j ∈ F.V x := sub (hu.subset hj)
    have y : j ∈ u.W := hj
    simp [Flag.push,Flag.base,q,ut j y]

lemma Compatible.push (e : F.Compatible xs m M r u v)
    (h : F.Ready xs m M) (hx : x ∈ xs) (top : ∀ z ∈ xs, z ≤ x)
    {k l : ℕ} (hk : k ≤ F.steps x) (hl : l ≤ F.steps x) (step : l = k ∨ l = k+1) :
    F.Compatible xs m M (r+1) (F.push x k u) (F.push x l v) := by
  refine ⟨e.left.push h hx top hk,e.right.push h hx top hl,le_rfl,e.block,?_⟩
  intro i
  have a := close (h.parameter hx hk) (e.distance i) ((F.base x).log i)
  have b : |(F.push x k v).log i - (F.push x l v).log i| ≤ 1 := by
    rcases step with rfl|rfl
    · simp
    simpa only [Flag.push,Nat.cast_add,Nat.cast_one] using
      small_step (e.right.bound i) ((h.base hx).bound i) (h.large hx) (h.count _ hx) k
  exact (abs_sub_le _ ((F.push x k v).log i) _).trans (add_le_add a b)

lemma Compatible.ratio (e : F.Compatible xs m M r u v) (a : D) :
    exp (-r) ≤ exp (u.log a - v.log a) ∧ exp (u.log a - v.log a) ≤ exp r := by
  simp only [Real.exp_le_exp]
  exact abs_le.mp (e.distance a)

end Flag

end
end HaefligerThurston.Assembly.Frame
