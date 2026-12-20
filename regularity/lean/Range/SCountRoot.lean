import Range.SIncidence

/-! # Distinguishing the staircase in the incidence sum -/
noncomputable section
namespace HTRange.S
variable {p B : ℕ}

@[simp] theorem vertices_zero (t : Cell p B p) : vertices t 0 = t.V := by
  funext i
  exact zero_join B _

theorem not_outside_stair (p B : ℕ) : ¬ Outside B (List.ofFn (stair p)) := by
  rintro ⟨l,e,_,h⟩
  have h0 := h (stair p 0) (List.mem_ofFn.mpr ⟨0,rfl⟩)
  have h1 := h (stair p (Fin.last p)) (List.mem_ofFn.mpr ⟨Fin.last p,rfl⟩)
  rw [stair_time,pow_zero,mul_one,stair_last] at h1
  rw [stair_time,pow_zero,mul_one,stair_zero] at h0
  exact Nat.zero_ne_one (h0.trans h1.symm)

theorem incidence_root (hp : 0 < p) (hB : 2 ≤ B) :
    incidence (show 0 < B by omega) (stair_shape p B hB) 0 = 1 := by
  rw [incidence_word hp hB,vertices_zero,stair_shape_V,coeff_Q_stair]
  rw [vertices_zero,stair_shape_V]
  exact not_outside_stair p B


theorem incidence_support (hp : 0 < p) (hB : 2 ≤ B) (t : Cell p B p) (a : Addr p)
    (ht : ¬ Outside B (List.ofFn (vertices t a)))
    (hi : incidence (show 0 < B by omega) t a ≠ 0) :
    a = 0 ∧ (t = stair_shape p B hB ∨ ∃ c, ∀ i, (point B (t.V i)).val c = 0) := by
  rw [incidence_word hp hB t a ht] at hi
  have h0 := (Q_support _ _ _ hi).2.1
  rw [List.ofFn_succ, List.head?_cons, Option.some.injEq] at h0
  have hb : 0 < B := by omega
  have ha := anchor_eq_zero_of_eq_zero hb _ h0
  unfold vertices at ha
  rw [anchor_join hb, t.normal, join_zero] at ha
  subst a
  rw [vertices_zero] at hi
  refine ⟨rfl,?_⟩
  rcases coeff_Q_cases t.V hi with ⟨he,_⟩ | h
  · exact Or.inl (Cell.V_injective he)
  · exact Or.inr h

end HTRange.S

