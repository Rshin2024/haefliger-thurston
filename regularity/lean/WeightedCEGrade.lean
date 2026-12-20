import WeightedCETransport
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Homogeneous Laurent slots and the total-weight decomposition

Only finite algebraic supports are used. Slots carry a specific exponent
even when their underlying vector is zero. Rational scalars remain in
their own slots.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open ExteriorAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℚ L]

structure Grading (L : Type) [LieRing L] [LieAlgebra ℚ L] where
  G : ℤ → Submodule ℚ L
  coeff : L →ₗ[ℚ] (ℤ →₀ L)
  single : ∀ a, ∀ x ∈ G a, coeff x = Finsupp.single a x
  bracket : ∀ a b, ∀ x ∈ G a, ∀ y ∈ G b, ⁅x,y⁆ ∈ G (a+b)

namespace Grading

structure Slot (G : Grading L) where
  wt : ℤ
  val : L
  pure : val ∈ G.G wt

variable {G : Grading L}

def br (x y : Slot G) : Slot G :=
  ⟨x.wt+y.wt,⁅x.val,y.val⁆,G.bracket _ _ _ x.pure _ y.pure⟩

def word : List (Slot G) → E L
  | [] => 1
  | x :: xs => ι ℚ x.val * word xs

def mass (xs : List (Slot G)) := (xs.map Slot.wt).sum

def good (a : ℤ) (xs : List (Slot G)) := ∀ x ∈ xs, a ≤ x.wt

@[simp] lemma mass_nil : mass ([] : List (Slot G)) = 0 := rfl
@[simp] lemma mass_cons (x : Slot G) (xs : List (Slot G)) :
    mass (x::xs) = x.wt + mass xs := rfl

variable {a b t : ℤ} {xs : List (Slot G)} {x : Slot G} {k : ℕ} {z : E L}

lemma good_cons : good a (x::xs) ↔ a ≤ x.wt ∧ good a xs := by
  simp [good]

lemma good_mass (ha : 0 ≤ a) (h : good a xs) : 0 ≤ mass xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => rw [mass_cons]; exact add_nonneg (ha.trans (good_cons.mp h).1) (ih (good_cons.mp h).2)

/-- A homogeneous positive chain subspace before truncation. -/
def part (G : Grading L) (a : ℤ) (k : ℕ) (t : ℤ) :=
  Submodule.span ℚ {z : E L | ∃ xs : List (Slot G),
    good a xs ∧ xs.length = k ∧ mass xs = t ∧ z = word xs}

def pos (G : Grading L) (a : ℤ) (k : ℕ) :=
  Submodule.span ℚ {z : E L | ∃ t, z ∈ G.part a k t}

lemma word_part (h : good a xs) : word xs ∈ G.part a xs.length (mass xs) :=
  Submodule.subset_span ⟨xs,h,rfl,rfl,rfl⟩

lemma part_pos (hz : z ∈ G.part a k t) : z ∈ G.pos a k :=
  Submodule.subset_span ⟨t,hz⟩

lemma word_pos (h : good a xs) : word xs ∈ G.pos a xs.length := part_pos (word_part h)

variable {A : Type} [AddCommGroup A] [Module ℚ A]

lemma part_map (f : E L →ₗ[ℚ] A) {T : Submodule ℚ A} (hz : z ∈ G.part a k t)
    (h : ∀ xs : List (Slot G), good a xs → xs.length=k → mass xs=t → f (word xs) ∈ T) :
    f z ∈ T := by
  refine show z ∈ T.comap f from Submodule.span_le.mpr ?_ hz
  rintro _ ⟨xs,hx,hk,ht,rfl⟩
  exact h xs hx hk ht

lemma pos_map (f : E L →ₗ[ℚ] A) {T : Submodule ℚ A} (hz : z ∈ G.pos a k)
    (h : ∀ t, ∀ y ∈ G.part a k t, f y ∈ T) : f z ∈ T := by
  refine show z ∈ T.comap f from Submodule.span_le.mpr ?_ hz
  rintro y ⟨t,hy⟩
  exact h t y hy

lemma part_eq (f g : E L →ₗ[ℚ] A) (hz : z ∈ G.part a k t)
    (h : ∀ xs : List (Slot G), good a xs → xs.length=k → mass xs=t → f (word xs) = g (word xs)) :
    f z = g z := by
  apply sub_eq_zero.mp
  refine part_map (f-g) (T := ⊥) hz ?_
  intro _ hx hk ht
  rw [Submodule.mem_bot,LinearMap.sub_apply,h _ hx hk ht,sub_self]

lemma pos_eq (f g : E L →ₗ[ℚ] A) (hz : z ∈ G.pos a k)
    (h : ∀ t, ∀ y ∈ G.part a k t, f y = g y) : f z = g z := by
  apply sub_eq_zero.mp
  refine pos_map (f-g) (T := ⊥) hz ?_
  intro t y hy
  rw [Submodule.mem_bot,LinearMap.sub_apply,h t y hy,sub_self]

lemma word_degree (xs : List (Slot G)) : word xs ∈ W ⊤ xs.length := by
  induction xs with
  | nil => exact unit_mem
  | cons x xs ih => exact cons_mem Submodule.mem_top ih

lemma pos_degree (hz : z ∈ G.pos a k) : z ∈ W ⊤ k := by
  refine pos_map (LinearMap.id : E L →ₗ[ℚ] E L) (T := W ⊤ k) hz ?_
  intro t y hy
  refine part_map LinearMap.id hy ?_
  rintro xs _ rfl _
  exact word_degree xs

lemma pos_mono {a' : ℤ} (h : a' ≤ a) : G.pos a k ≤ G.pos a' k := by
  intro z hz
  refine pos_map (LinearMap.id : E L →ₗ[ℚ] E L) (T := G.pos a' k) hz ?_
  intro t y hy
  refine part_map LinearMap.id hy ?_
  rintro xs hx rfl _
  exact word_pos (fun x h' => h.trans (hx x h'))

def leftMul (u : E L) : E L →ₗ[ℚ] E L where
  toFun z := u*z
  map_add' := mul_add u
  map_smul' := by intros; simp

lemma cons_part (hx : a ≤ x.wt) (hz : z ∈ G.part a k t) :
    ι ℚ x.val * z ∈ G.part a (k+1) (x.wt+t) := by
  have h : ∀ ys : List (Slot G), good a ys → ys.length = k → mass ys = t →
      leftMul (ι ℚ x.val) (word ys) ∈ G.part a (k+1) (x.wt+t) := by
    intro ys hy hk ht
    have q := word_part (good_cons.mpr ⟨hx,hy⟩ : good a (x::ys))
    rw [mass_cons,List.length_cons,hk,ht,word] at q
    exact q
  exact part_map _ hz h

lemma act_word (ha : 0 ≤ a) (hx : a ≤ x.wt) (h : good a xs) :
    act x.val (word xs) ∈ G.part a xs.length (x.wt+mass xs) := by
  induction xs with
  | nil => rw [word,act_one]; exact Submodule.zero_mem _
  | cons y xs ih =>
    obtain ⟨hy,hys⟩ := good_cons.mp h
    rw [word,act_cons,mass_cons,List.length_cons]
    apply Submodule.add_mem
    · rw [← add_assoc]
      exact cons_part (x := br x y) (by change a ≤ x.wt+y.wt; omega) (word_part hys)
    · rw [add_left_comm]
      exact cons_part hy (ih hys)

lemma d_word (ha : 0 ≤ a) (h : good a xs) :
    d (word xs) ∈ G.part a (xs.length-1) (mass xs) := by
  induction xs with
  | nil => rw [word,d_one]; exact Submodule.zero_mem _
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := good_cons.mp h
    rw [word,d_cons,List.length_cons,Nat.add_sub_cancel,mass_cons]
    refine Submodule.sub_mem _ (act_word ha hx hxs) ?_
    cases xs with
    | nil => rw [word,d_one,mul_zero]; exact Submodule.zero_mem _
    | cons y ys => exact cons_part hx (ih hxs)

lemma d_part (ha : 0 ≤ a) (hz : z ∈ G.part a k t) : d z ∈ G.part a (k-1) t := by
  refine part_map d hz ?_
  rintro xs h rfl rfl
  exact d_word ha h

lemma d_pos (ha : 0 ≤ a) (hz : z ∈ G.pos a k) : d z ∈ G.pos a (k-1) := by
  exact pos_map d hz (fun _ _ hy => part_pos (d_part ha hy))

end Grading
end
end HaefligerThurston.WeightedCE
