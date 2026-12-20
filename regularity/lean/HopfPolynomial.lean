import WeightedCEBandComplex

/-!
# Finite Lie-polynomial multiplication in exponential coordinates

For the dilation and nilpotence deductions the BCH coefficients need
not be computed. It suffices that the product is x+y plus a finite
rational linear combination of iterated brackets of length at least two.
-/

noncomputable section
namespace HaefligerThurston.Hopf
open WeightedCE

/-- A bracketed monomial in the two inputs of a product. -/
inductive Term where
  | first
  | second
  | bracket (u v : Term)

abbrev Terms := List (ℚ × Term × Term)

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {H : Type} [Group H]

def Term.eval (x y : L) : Term → L
  | .first => x
  | .second => y
  | .bracket u v => ⁅u.eval x y, v.eval x y⁆

def correction (x y : L) : Terms → L
  | [] => 0
  | (c,u,v)::ts => c • ⁅u.eval x y, v.eval x y⁆ + correction x y ts

def law (ts : Terms) (x y : L) := x + y + correction x y ts

section Stable
variable {I : Submodule ℚ L} (s : Stable I) {x y : L} (h : ⁅x,y⁆ ∈ I)
include s h

lemma pair_mem {u v : L} (a : u = x ∨ u = y ∨ u ∈ I) (b : v = x ∨ v = y ∨ v ∈ I) :
    ⁅u,v⁆ ∈ I := by
  rcases a with rfl|rfl|a
  · rcases b with rfl|rfl|b
    · rw [lie_self]; exact I.zero_mem
    · exact h
    · exact s _ _ b
  · rcases b with rfl|rfl|b
    · rw [← lie_skew]; exact I.neg_mem h
    · rw [lie_self]; exact I.zero_mem
    · exact s _ _ b
  · exact s.left a _

lemma term_mem (t : Term) : t.eval x y = x ∨ t.eval x y = y ∨ t.eval x y ∈ I := by
  induction t with
  | first => exact Or.inl rfl
  | second => exact Or.inr (Or.inl rfl)
  | bracket _ _ hu hv => exact Or.inr (Or.inr (pair_mem s h hu hv))

lemma correction_mem (ts : Terms) : correction x y ts ∈ I := by
  induction ts with
  | nil => exact I.zero_mem
  | cons t ts ih =>
    obtain ⟨c,u,v⟩ := t
    exact I.add_mem (I.smul_mem c (pair_mem s h (term_mem s h u) (term_mem s h v))) ih

end Stable

lemma law_add {x y : L} (h : ⁅x,y⁆ = 0) (ts : Terms) : law ts x y = x+y := by
  have s : Stable (⊥ : Submodule ℚ L) := by
    intro z w hw
    rw [Submodule.mem_bot] at hw ⊢
    rw [hw,lie_zero]
  have e := correction_mem s (show ⁅x,y⁆ ∈ (⊥ : Submodule ℚ L) from h) ts
  rw [Submodule.mem_bot] at e
  rw [law, e,add_zero]

lemma eval_equiv (e : L ≃ₗ⁅ℚ⁆ L) (x y : L) (t : Term) :
    e (t.eval x y) = t.eval (e x) (e y) := by
  induction t with
  | first | second => rfl
  | bracket u v hu hv => rw [Term.eval, Term.eval, e.map_lie, hu, hv]

lemma correction_equiv (e : L ≃ₗ⁅ℚ⁆ L) (x y : L) (ts : Terms) :
    e (correction x y ts) = correction (e x) (e y) ts := by
  induction ts with
  | nil => exact map_zero e
  | cons t ts ih =>
    obtain ⟨c,u,v⟩ := t
    rw [correction,correction,map_add,map_smul,e.map_lie,eval_equiv,eval_equiv,ih]

/-- The group model input. An actual finite nilpotent BCH product has
this form. The group structure and its multiplication formula are data. -/
structure Model (L H : Type) [LieRing L] [LieAlgebra ℚ L] [Group H] where
  exp : L ≃ H
  terms : Terms
  product : ∀ x y, exp (law terms x y) = exp x * exp y

namespace Model
variable (M : Model L H)

lemma exp_add {x y : L} (h : ⁅x,y⁆ = 0) : M.exp (x+y) = M.exp x * M.exp y := by
  rw [← M.product, law_add h]

@[simp] lemma exp_zero : M.exp 0 = 1 := by
  have e := M.exp_add (lie_self (0:L))
  rw [zero_add] at e
  exact (mul_left_cancel (show M.exp 0 * M.exp 0 = M.exp 0 * 1 by rw [← e,mul_one]))

@[simp] lemma exp_neg (x : L) : M.exp (-x) = (M.exp x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← M.exp_add (by rw [neg_lie,lie_self,neg_zero]),neg_add_cancel,M.exp_zero]

lemma exp_pow (x : L) (n : ℕ) : M.exp ((n:ℚ) • x) = (M.exp x)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,add_smul,one_smul,M.exp_add (by rw [smul_lie,lie_self,smul_zero]),
      ih,pow_succ]

def transport (e : L ≃ₗ⁅ℚ⁆ L) : H ≃* H where
  toEquiv := (M.exp.symm.trans e.toLinearEquiv.toEquiv).trans M.exp
  map_mul' a b := by
    obtain ⟨x,rfl⟩ := M.exp.surjective a
    obtain ⟨y,rfl⟩ := M.exp.surjective b
    change M.exp (e (M.exp.symm (M.exp x * M.exp y))) =
      M.exp (e (M.exp.symm (M.exp x))) * M.exp (e (M.exp.symm (M.exp y)))
    rw [← M.product, M.exp.symm_apply_apply, M.exp.symm_apply_apply,
      M.exp.symm_apply_apply, ← M.product, law, law, map_add e, map_add e, correction_equiv]

@[simp] lemma transport_exp (e : L ≃ₗ⁅ℚ⁆ L) (x : L) :
    M.transport e (M.exp x) = M.exp (e x) := by
  change M.exp (e (M.exp.symm (M.exp x))) = _
  rw [M.exp.symm_apply_apply]

def subgroup {I : Submodule ℚ L} (s : Stable I) : Subgroup H where
  carrier := M.exp '' (I : Set L)
  one_mem' := ⟨0,I.zero_mem,M.exp_zero⟩
  inv_mem' := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨-x,I.neg_mem hx,M.exp_neg x⟩
  mul_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,I.add_mem (I.add_mem hx hy) (correction_mem s (s x y hy) _), M.product x y⟩

lemma exp_mem {I : Submodule ℚ L} (s : Stable I) (x : L) :
    M.exp x ∈ M.subgroup s ↔ x ∈ I := by
  constructor
  · rintro ⟨y,hy,e⟩
    exact M.exp.injective e ▸ hy
  · exact fun h => ⟨x,h,rfl⟩

lemma difference {I : Submodule ℚ L} (s : Stable I) {x y : L} (h : x-y ∈ I) :
    M.exp x * (M.exp y)⁻¹ ∈ M.subgroup s := by
  have hb : ⁅x,-y⁆ ∈ I := by
    have H := s.left h (-y)
    rwa [sub_lie,lie_neg y y,lie_self,neg_zero,sub_zero] at H
  rw [← M.exp_neg, ← M.product, M.exp_mem, law, ← sub_eq_add_neg]
  exact I.add_mem h (correction_mem s hb _)

open scoped commutatorElement in
lemma commutator_mem {I : Submodule ℚ L} (s : Stable I) {x y : L} (h : ⁅x,y⁆ ∈ I) :
    ⁅M.exp x,M.exp y⁆ ∈ M.subgroup s := by
  have hr : ⁅y,x⁆ ∈ I := by rw [← lie_skew]; exact I.neg_mem h
  have hd : law M.terms x y - law M.terms y x ∈ I := by
    rw [law,law,add_comm y x, add_sub_add_left_eq_sub]
    exact I.sub_mem (correction_mem s h _) (correction_mem s hr _)
  have he := M.difference s hd
  rw [M.product,M.product,mul_inv_rev,← mul_assoc] at he
  exact he

end Model
end HaefligerThurston.Hopf
