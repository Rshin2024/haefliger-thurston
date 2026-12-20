import FiniteCritical.ControlBounds

/-! # Uniform support and jet estimates after inserting fixed entries -/
noncomputable section
namespace Critical

open Equiv Metric
open scoped commutatorElement

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r m : ℕ} {R R' a b : ℝ} {f g : Perm E}

theorem actors_valid (A : Perm E) (F : List (Perm E)) (n : ℕ) (hA : Actor R A)
    (hF : ∀ x ∈ F, Actor R x) :
    ∀ x ∈ Word.actors A F n, Actor R x := by
  have base : ∀ x ∈ Word.block A F, Actor R x := by
    intro x hx
    rw [Word.block,List.mem_append,List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl <;> first | exact hA | exact hA.inv
    · exact hF x hx
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact (hF y hy).inv
  induction n with
  | zero => simp [Word.actors]
  | succ n ih =>
    rw [Word.actors]
    intro x hx
    exact (List.mem_append.mp hx).elim (base x) (ih x)

theorem moving_bound [ProperSpace E] (r : ℕ) (A : Perm E) (F : List (Perm E))
    (hA : Actor R' A) (hF : ∀ x ∈ F, Actor R' x) (rr : R ≤ R') :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ a : ℝ, 0 ≤ a → a ≤ 1 → ∀ x : Perm E,
        Word.Moving (Small r R a) A F x → Small r R' (B*a) x := by
  have ha : ∀ x ∈ A :: F, Actor R' x := List.forall_mem_cons.mpr ⟨hA,hF⟩
  obtain ⟨C,hc,uk⟩ := Actor.list_bound r _ ha
  let B := max C (2 + Calculus.cost r)
  have hB : 1 ≤ B := hc.trans (le_max_left _ _)
  refine ⟨B,hB,?_⟩
  intro a han ha1 x hx
  have hb := le_mul_of_one_le_left han hB
  rcases hx with he | hs | ⟨y,z,hy,hz,he⟩ | ⟨g,hg,y,hy,he⟩
  · rw [he]
    exact (Small.one r R).mono rr (han.trans hb)
  · exact hs.mono rr hb
  · rw [he]
    apply (hy.mul hz ha1).mono rr
    have hp := Calculus.cost_nonneg r
    calc
      _ ≤ a + a * (1 + Calculus.cost r * 1) := by gcongr
      _ = (2 + Calculus.cost r) * a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) han
  · rw [he]
    exact (uk _ hg a ha1 y (hy.mono rr le_rfl)).mono le_rfl
      (mul_le_mul_of_nonneg_right (le_max_left ..) han)

end Critical
