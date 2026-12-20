import Family.MSplice
import Family.MManyDefs

/-! Unselected branches consist of a fixed prefix and a small tail. -/
noncomputable section
namespace HTFamily.Many
open M Filter Equiv
open scoped Topology

def Quiet (a : Code) (N : ℕ) (c : ℕ → Code) : Prop :=
  ∀ n j, j < N+n+1 → c n j = before a N j

theorem quiet_head {d : ℕ} [NeZero d] {δ : ℝ} {L : Layout d δ} (A : Tests L)
    {a : Code} {N : ℕ} {c : ℕ → Code} (hq : Quiet a N c) :
    ∃ (p : D d) (r : Maps d) (ε : ℕ → ℝ), CHead (fun n => A.patch (c n)) 1 p r ε := by
  let p : Maps d := fun _ => A.patch (before a N)
  let r : Maps d := fun n => A.patch (after (c n) N)
  have hp : uniformD p := A.uniform_patch (fun _ => before a N)
  have hr : uniformD r := A.uniform_patch (fun n => after (c n) N)
  have split : (fun n => A.patch (c n)) = r * p := by
    funext n
    apply Perm.ext
    intro x
    change A.patch (c n) x = A.patch (after (c n) N) (A.patch (before a N) x)
    by_cases hx : ∃ j, x ∈ L.s j
    · obtain ⟨j, hj⟩ := hx
      rcases le_or_gt j N with h | h
      · rw [A.fixed_after _ h (A.stays _ j hj), A.inside _ j hj,
          A.inside _ j hj, hq n j (by omega)]
      · rw [A.fixed_before _ h.le hj, A.inside _ j hj, A.inside _ j hj]
        simp only [after, h, ite_true]
    · have hn := not_exists.mp hx
      rw [A.outside _ hn, A.outside _ hn, A.outside _ hn]
  have sep : ∀ n x, r n x = x ∨ p n x = x := by
    intro n x
    by_cases hx : ∃ j, x ∈ L.s j
    · obtain ⟨j, hj⟩ := hx
      rcases le_total j N with h | h
      · exact Or.inl (A.fixed_after _ h hj)
      · exact Or.inr (A.fixed_before _ h hj)
    · exact Or.inl (A.outside _ (not_exists.mp hx))
  have empty (n j : ℕ) (hj : j < n) : after (c n) N j = 0 := by
    by_cases h : N < j
    · simp [after, h, hq n j (by omega), before, not_lt.mpr h.le]
    · simp [after, h]
  obtain ⟨v, ε, he, hs, hb, h₀, h₁, _⟩ := HTNegative.M.tail_budget L.summ L.pos
  have small (n : ℕ) : Critical.Small (d+1) 1 (ε n) (r n) :=
    (A.small_tail _ (empty n) (v n) (hs n) (h₀ n) (h₁ n)).mono le_rfl (hb n)
  have h1 : uniformD (1 : Maps d) := by
    refine ⟨1,le_rfl,fun _ => ?_⟩
    change Critical.Small (d+1) 1 1 (1 : D d) ∧ Critical.Small (d+1) 1 1 (1 : D d)⁻¹
    rw [inv_one]
    exact ⟨small_one zero_le_one,small_one zero_le_one⟩
  refine ⟨p 0,r,ε,A.uniform_patch c,h1,hp,hr,?_,fun _ _ => Or.inr rfl,?_,small,he⟩
  · intro n
    change A.patch (c n) = r n * (p n * 1)
    rw [mul_one]
    exact congrFun split n
  · intro n x
    change r n x = x ∨ (p n * 1) x = x
    rw [mul_one]
    exact sep n x

end HTFamily.Many
