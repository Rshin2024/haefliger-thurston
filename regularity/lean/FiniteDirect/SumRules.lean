import FiniteDirect.SumWords

/-!
# The word operations used by the replacement scheme

These identities hold in every group, so in particular they hold in a
free group and may supply the law of a move. The last lemmas also give
their formulation with arbitrary lifts in a central extension.
-/

open scoped commutatorElement
namespace FiniteOrderTools.Summation
noncomputable section
variable {G E H X : Type} [Group G] [Group E] [Group H]

/-- Apply a function to both arguments of every commutator. -/
def onWord (f : G → H) (w : Word G) : Word H := w.map (fun x => (f x.1, f x.2))

lemma val_map (f : G →* H) (w : Word G) : val (onWord f w) = f (val w) := by
  induction w with
  | nil => simp [onWord,val]
  | cons x xs ih =>
    change ⁅f x.1,f x.2⁆ * val (onWord f xs) = f (⁅x.1,x.2⁆ * val xs)
    rw [ih,map_mul,map_commutatorElement]

/-- Invert a list by reversing its order and swapping every pair. -/
def rev (w : Word G) : Word G := w.reverse.map Prod.swap

@[simp] lemma val_rev (w : Word G) : val (rev w) = (val w)⁻¹ := by
  induction w with
  | nil => simp [val,rev]
  | cons x xs ih =>
    have h : rev (x :: xs) = rev xs ++ [x.swap] := by simp [rev]
    rw [h,val_append,ih]
    simp [val]

def conjugate (g : G) := onWord (MulAut.conj g)

@[simp] lemma val_conjugate (g : G) (w : Word G) :
    val (conjugate g w) = g * val w * g⁻¹ :=
  val_map (MulAut.conj g).toMonoidHom w

lemma val_singleton (a b : G) : val [(a,b)] = ⁅a,b⁆ := by simp [val]

lemma entry_beyond (w : Word G) (n : ℕ) (h : w.length ≤ n) : entry w n = (1,1) := by
  simp [entry,List.getElem?_eq_none h]

lemma val_padded (w : Word G) (d : ℕ) (h : w.length ≤ d) :
    run (fun k => ⁅(entry w k).1,(entry w k).2⁆) d = val w := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [run_add,← val_run]
  have htail : (fun i => ⁅(entry w (w.length+i)).1,(entry w (w.length+i)).2⁆) =
      fun _ => 1 := by
    funext i
    rw [entry_beyond _ _ (by omega)]
    exact commutatorElement_self _
  rw [htail,run_ones,mul_one]

/-- A list identity may be padded with blank pairs up to any common
width. This gives the precise free-group premise in `Packing.Move`. -/
theorem pad_law (w v : Word (FreeGroup X)) (d : ℕ) (hw : w.length ≤ d)
    (hv : v.length ≤ d) (he : val w = val v) :
    run (product (entry w)) d = run (product (entry v)) d :=
  (val_padded w d hw).trans (he.trans (val_padded v d hv).symm)

lemma blank_swap (a : G × G) : val [a,(1,1)] = val [(1,1),a] := by simp [val]

lemma cancel_word (w : Word G) : val (w ++ rev w) = 1 := by simp

/-- Move the second list to the left, keeping the first unchanged. -/
lemma move_left (u v : Word G) :
    val (u ++ v) = val (conjugate (val u) v ++ u) := by simp

/-- Literal expansion of a commutator of lists. -/
lemma expand_word (u v : Word G) :
    val [(val u,val v)] = val (u ++ v ++ rev u ++ rev v) := by
  rw [val_singleton,commutatorElement_def]
  simp [mul_assoc]

/-- When the second argument is factored into commutators, only its
factors and their conjugates remain. -/
lemma eliminate_word (u : G) (v : Word G) :
    val [(u,val v)] = val (conjugate u v ++ rev v) := by
  rw [val_singleton,commutatorElement_def]
  simp

/-- Insert the two error terms in the order in which they actually
occur. The first is conjugated by a, the last by b. -/
lemma split_errors (a e b f : G) :
    ⁅a*e,b*f⁆ =
      (a * ⁅e,b⁆ * a⁻¹) * ⁅a,b⁆ * (b * ⁅a*e,f⁆ * b⁻¹) := by
  rw [commutatorElement_mul_right_eq_mul_conj,commutatorElement_mul_left_eq_conj_mul]
  simp only [mul_assoc]

lemma split_error_word (a e b f : G) :
    val [(a*e,b*f)] = val (conjugate a [(e,b)] ++ [(a,b)] ++ conjugate b [(a*e,f)]) := by
  simp only [val_append,val_conjugate,val_singleton]
  exact split_errors a e b f

/-- S is an arbitrary choice of lifted words. -/
def defect (S : G → E) (x y : G) := S x * S y * (S (x*y))⁻¹

lemma collect (S : G → E) (x y : G) : S x * S y = defect S x y * S (x*y) := by
  simp [defect]

lemma defect_unit (S : G → E) : S 1 = defect S 1 1 := by simp [defect]

lemma defect_inverse (S : G → E) (x : G) :
    (S x)⁻¹ = S x⁻¹ * (S 1)⁻¹ * (defect S x x⁻¹)⁻¹ := by
  rw [defect,mul_inv_cancel]
  group

namespace Central
variable (C : Central E G)

lemma conjugate_bracket (x : E) (a b : G) :
    x * C.bracket a b * x⁻¹ =
      C.bracket (C.p x * a * (C.p x)⁻¹) (C.p x * b * (C.p x)⁻¹) := by
  rw [bracket,conjugate_commutatorElement]
  symm
  apply C.bracket_eq <;> simp

lemma split_bracket {x y a e b f : G} (hx : x = a*e) (hy : y = b*f) :
    C.bracket x y =
      (C.lift a * C.bracket e b * (C.lift a)⁻¹) * C.bracket a b *
        (C.lift b * C.bracket x f * (C.lift b)⁻¹) := by
  have he : C.p (C.lift a * C.lift e) = x := by simp [hx]
  have hf : C.p (C.lift b * C.lift f) = y := by simp [hy]
  rw [C.bracket_eq he hf,split_errors,C.bracket_eq he (C.p_lift f)]
  rfl

lemma eliminate_bracket {u : E} {v : G} (w : Word E) (h : C.p (val w) = v) :
    C.bracket (C.p u) v = val (conjugate u w ++ rev w) := by
  rw [C.bracket_eq rfl h, ← eliminate_word,val_singleton]

end Central
end
end FiniteOrderTools.Summation
