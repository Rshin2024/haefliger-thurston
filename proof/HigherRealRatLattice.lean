import HigherRealRatCover

/-! Application to the action by translations in one rational direction. -/

noncomputable section
namespace HaefligerThurston.RationalCE
open Homogeneous Filter

abbrev Line := Multiplicative ℚ
def stepSize (i : ℕ) : ℚ := (i.factorial:ℚ)⁻¹
def generator (i : ℕ) : Line := Multiplicative.ofAdd (stepSize i)

lemma size_ne (i : ℕ) : stepSize i ≠ 0 := by
  apply inv_ne_zero
  exact_mod_cast (Nat.factorial_ne_zero i)

lemma gen_power (i : ℕ) (x : Line) (k : ℤ) (h : x.toAdd * i.factorial = k) :
    Motion.Power (generator i) x := by
  refine ⟨k, Multiplicative.toAdd.injective ?_⟩
  change k • (i.factorial:ℚ)⁻¹ = x.toAdd
  rw [zsmul_eq_mul, ← h, mul_inv_cancel_right₀]
  exact_mod_cast (Nat.factorial_ne_zero i)

lemma nested (i : ℕ) : Motion.Power (generator (i+1)) (generator i) := by
  apply gen_power _ _ ((i:ℤ)+1)
  change (i.factorial:ℚ)⁻¹ * _ = _
  rw [Nat.factorial_succ]
  push_cast
  have hn : (i.factorial:ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  field_simp

lemma covered (x : Line) : ∀ᶠ i : ℕ in atTop, Motion.Power (generator i) x := by
  refine eventually_atTop.mpr ⟨x.toAdd.den,?_⟩
  intro i hi
  obtain ⟨k,hk⟩ := Nat.dvd_factorial x.toAdd.den_pos hi
  apply gen_power _ _ (x.toAdd.num * k)
  rw [hk];push_cast
  rw [← mul_assoc, Rat.mul_den_eq_num]

def height (i : ℕ) (x : Line) : ℤ := ⌊x.toAdd / stepSize i⌋

lemma inc_height (i : ℕ) (x : Line) : height i (generator i*x) = height i x + 1 := by
  change ⌊(stepSize i + x.toAdd) / stepSize i⌋ = _
  rw [add_div,div_self (size_ne i),add_comm,Int.floor_add_one];rfl

variable {V : Type} [AddCommGroup V] [Module ℚ V]

def translate (x : V) : Motion Line (P V) where
  tr a := change (IsMap.id.add (IsMap.const (a.toAdd • x)))
  unit f := P_ext fun z => by
    change f.val (z+(0:ℚ) • x) = f.val z
    rw [zero_smul,add_zero]
  mul a b f := P_ext fun z => by
    change f.val (z + a.toAdd • x + b.toAdd • x) = f.val (z + (b.toAdd + a.toAdd) • x)
    rw [add_smul,add_comm (b.toAdd • x),add_assoc]

lemma translate_apply (x : V) (a : Line) (f : P V) (z : V) :
    ((translate x).tr a f).val z = f.val (z + a.toAdd • x) := rfl

def factorialCover {x : V} (hx : x ≠ 0) : (translate x).Cover where
  gen := generator
  nested := nested
  cover := covered
  fix i a ha g := by
    have h (z : V) : a.val (z + stepSize i • x) = a.val z :=
      congrArg (fun f : P V => f.val z) ha
    ext z
    have he := translation_kernel a h z (g.toAdd / stepSize i)
    rwa [smul_smul, div_mul_cancel₀ _ (size_ne i)] at he
  solve i n f hi hc := by
    apply Motion.solve_generator _ _ (height i) (inc_height i) _ f hi hc
    intro a
    obtain ⟨b,hb⟩ := translation_surjective (smul_ne_zero (size_ne i) hx) a
    exact ⟨b,P_ext hb⟩

theorem translate_acyclic {x : V} (hx : x ≠ 0) (n : ℕ) :
    (translate x).Acyclic (n+1) := (factorialCover hx).acyclic n

end HaefligerThurston.RationalCE
