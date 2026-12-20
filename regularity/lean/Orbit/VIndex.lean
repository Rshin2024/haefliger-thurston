import Orbit.VBase

/-! # Measurable least representatives and the left action on tie classes -/

noncomputable section
namespace HTOrbit.V.Space

variable {G : Type} [Group G] [Countable G] (s : Space G)

private def code (a : G) : ℕ := by
  classical
  exact if a = 1 then 0 else (Countable.exists_injective_nat G).choose a + 1

private theorem code_one : code (1 : G) = 0 := by
  simp [code]

private theorem code_inj : Function.Injective (code (G := G)) := by
  classical
  intro a b h
  by_cases ha : a = 1
  · by_cases hb : b = 1
    · exact ha.trans hb.symm
    · simp [code, ha, hb] at h
  · by_cases hb : b = 1
    · simp [code, ha, hb] at h
    · apply (Countable.exists_injective_nat G).choose_spec
      simpa [code, ha, hb] using h

def first (x : s.X) (a : G) : Prop :=
  ∀ b, s.tie x a b → code a ≤ code b

abbrev O (x : s.X) := {a : G // s.first x a}

theorem first_meas (a : G) : MeasurableSet {x | s.first x a} := by
  apply measurableSet_setOfPred.mpr
  unfold first
  exact Measurable.forall (p := fun b x => s.tie x a b → code a ≤ code b)
    fun b => (measurableSet_setOfPred.mp (s.tie_meas a b)).imp measurable_const

private theorem exists_rep (x : s.X) (a : G) : ∃ b : s.O x, s.tie x b.val a := by
  classical
  have h : ∃ n : ℕ, ∃ b : G, s.tie x b a ∧ code b = n :=
    ⟨code a, a, (s.tie_equiv x).refl a, rfl⟩
  obtain ⟨b, hb, he⟩ := Nat.find_spec h
  refine ⟨⟨b, ?_⟩, hb⟩
  intro c hc
  rw [he]
  exact Nat.find_min' h ⟨c, (s.tie_equiv x).trans ((s.tie_equiv x).symm hc) hb, rfl⟩

def rep (x : s.X) (a : G) : s.O x := (s.exists_rep x a).choose

theorem rep_tie (x : s.X) (a : G) : s.tie x (s.rep x a).val a :=
  (s.exists_rep x a).choose_spec

private theorem first_ext (x : s.X) {a b : s.O x} (h : s.tie x a.val b.val) :
    a = b := by
  apply Subtype.ext
  exact code_inj (le_antisymm (a.property b.val h) (b.property a.val ((s.tie_equiv x).symm h)))

theorem rep_eq (x : s.X) (a b : G) : s.rep x a = s.rep x b ↔ s.tie x a b := by
  have e := s.tie_equiv x
  constructor
  · intro h
    apply e.trans (e.symm (s.rep_tie x a))
    rw [h]
    exact s.rep_tie x b
  · intro h
    exact s.first_ext x (e.trans (s.rep_tie x a) (e.trans h (e.symm (s.rep_tie x b))))

theorem rep_val (x : s.X) (a : s.O x) : s.rep x a.val = a :=
  s.first_ext x (s.rep_tie x a.val)

def o (x : s.X) : s.O x := s.rep x 1

theorem o_val (x : s.X) : (s.o x).val = 1 := by
  apply code_inj
  apply le_antisymm ((s.o x).property 1 (s.rep_tie x 1))
  rw [code_one]
  exact Nat.zero_le _

theorem rep_mul (x : s.X) (g a : G) :
    s.rep x (g * (s.rep x a).val) = s.rep x (g * a) :=
  (s.rep_eq x _ _).mpr ((s.tie_left x g _ _).mpr (s.rep_tie x a))

def ρ (x : s.X) : G →* Equiv.Perm (s.O x) where
  toFun g :=
    { toFun := fun a => s.rep x (g * a.val)
      invFun := fun a => s.rep x (g⁻¹ * a.val)
      left_inv := by
        intro a
        change s.rep x (g⁻¹ * (s.rep x (g * a.val)).val) = a
        rw [s.rep_mul, inv_mul_cancel_left, s.rep_val]
      right_inv := by
        intro a
        change s.rep x (g * (s.rep x (g⁻¹ * a.val)).val) = a
        rw [s.rep_mul, mul_inv_cancel_left, s.rep_val] }
  map_one' := by
    apply Equiv.ext
    intro a
    change s.rep x (1 * a.val) = a
    rw [one_mul, s.rep_val]
  map_mul' g h := by
    apply Equiv.ext
    intro a
    change s.rep x (g * h * a.val) = s.rep x (g * (s.rep x (h * a.val)).val)
    rw [s.rep_mul, mul_assoc]

theorem ρ_tie (x : s.X) (g : G) (a : s.O x) :
    s.tie x (s.ρ x g a).val (g * a.val) :=
  s.rep_tie x (g * a.val)

end HTOrbit.V.Space
