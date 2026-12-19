import EvaluationInterpolation
/-!
# Low and high norm interpolation with a fixed derivative allowance
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f : Fun ι} {A B H : ℝ}
  {r m h : ℕ}

lemma jet_append (l t : List ι) (f : Fun ι) (x : Space ι) :
    jet f x (l++t) = jet (L t f) x l :=
  congrArg (value x) (partials_append _ _ _ _)

lemma At.word (l : List ι) {x : Space ι}
    (hf : At H (r+l.length) (m+l.length) A f x) : At H r m A (L l f) x := by
  intro t ht
  rw [←jet_append]
  simpa only [List.length_append, Nat.add_sub_add_right] using
    hf (t++l) (by simpa using ht)

theorem interpolate_shift (hH : 1 ≤ H) (h₀ : All 1 m 0 1 f)
    (h₁ : All 1 (h+m) 0 (H^h) f) :
    All H (h+m) m (8^(h*h)) f := by
  intro x l hl
  let a := l.take (l.length-m)
  let b := l.drop (l.length-m)
  have la : a.length = l.length-m := by simp [a]
  have lb : b.length ≤ m := by simp [b];omega
  have he : l = a++b := (List.take_append_drop _ _).symm
  have low (y : Space ι) : |value y (L b f)| ≤ 1 := by
    simpa [jet] using h₀ y b lb
  have high : All 1 h 0 (H^h) (L b f) := by
    intro y t ht
    rw [←jet_append]
    simpa using h₁ y (t++b) (by rw [List.length_append];omega)
  have hx := interpolate hH low high x a (by omega)
  rw [Nat.sub_zero, la] at hx
  rwa [show jet f x l = jet (L b f) x a from (congrArg (jet f x) he).trans (jet_append ..)]

lemma discard_weight {x : Space ι} (hH : 1 ≤ H) (hA : 0 ≤ A)
    (hB : H^h ≤ B) (hr : r ≤ h+m)
    (hf : At H r m A f x) :
    At 1 r 0 (A*B) f x := by
  intro l hl
  rw [one_pow, mul_one]
  exact (hf l hl).trans (mul_le_mul_of_nonneg_left
    ((pow_le_pow_right₀ hH (show l.length-m ≤ h by omega)).trans hB) hA)

theorem choose_scale {M : ℝ} (hM : 1 ≤ M) (h : ℕ) :
    ∃ H : ℝ, 1 ≤ H ∧ H^h ≤ M ∧ ∀ f : Fun ι, ∀ m,
      All 1 m 0 1 f → All 1 (h+m) 0 M f → All H (h+m) m (8^(h*h)) f := by
  by_cases e : h=0
  · subst h
    refine ⟨1,le_rfl,by simpa, fun f m h₀ _ => ?_⟩
    rw [Nat.zero_add, Nat.zero_mul, pow_zero]
    exact fun x => at_one (h₀ x) _
  · let H := M ^ (h:ℝ)⁻¹
    have hh : 1 ≤ H := Real.one_le_rpow hM (by positivity)
    have hp : H^h = M := Real.rpow_inv_natCast_pow (zero_le_one.trans hM) e
    exact ⟨H,hh,hp.le,fun _ _ h₀ h₁ => interpolate_shift hh h₀ (hp.symm ▸ h₁)⟩
end HaefligerThurston.Evaluation
