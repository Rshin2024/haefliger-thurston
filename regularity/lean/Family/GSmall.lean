import Family.GBlend

/-! # Realizing the two faces of a small commuting torus -/
noncomputable section
namespace HTFamily.G
open Critical

theorem commuting {d : ℕ} {f g : D d} (h : ∀ x, f x = x ∨ g x = x) : f*g = g*f := by
  have step (a b : D d) (e : ∀ x, a x = x ∨ b x = x) (x : E d) (hx : a x = x) :
      a (b x) = b (a x) := by
    rw [hx]
    rcases e (b x) with he|he
    · exact he
    · have hb : b x = x := b.injective he
      rw [hb, hx]
  apply Equiv.ext
  intro x
  rcases h x with e|e
  · exact step f g h x e
  · exact (step g f (fun y => (h y).symm) x e).symm

theorem can_realize (d : ℕ) [NeZero d] :
    ∃ δ : ℝ, 0 < δ ∧ ∀ f g : D d,
      Small (d+1) 1 δ f → Small (d+1) 1 δ g → ∃ t : J d 2, Affine (tri f g) t := by
  obtain ⟨η,hη,H⟩ := affine_exists d
  have hc := Calculus.cost_nonneg (d+1)
  let δ := min 1 (η / (2 + Calculus.cost (d+1)))
  have hd : 0 < δ := by unfold δ; positivity
  have h1 : δ ≤ 1 := min_le_left _ _
  have hh : δ * (2 + Calculus.cost (d+1)) ≤ η :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have he : δ ≤ η :=
    (le_mul_of_one_le_right hd.le (by linarith : 1 ≤ 2 + Calculus.cost (d+1))).trans hh
  refine ⟨δ,hd,?_⟩
  intro f g hf hg
  apply H
  intro i
  fin_cases i
  · change Small (d+1) 1 η (f*g)
    apply (hf.mul hg h1).mono le_rfl
    apply le_trans _ hh
    nlinarith [mul_le_of_le_one_right (mul_nonneg hd.le hc) h1]
  · exact hg.mono le_rfl he
  · exact (Small.one (d+1) 1).mono le_rfl hη.le

end HTFamily.G
