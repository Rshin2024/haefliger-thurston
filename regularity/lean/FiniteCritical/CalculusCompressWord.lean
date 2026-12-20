import FiniteCritical.CalculusCompression
import FiniteCritical.ControlBounds

/-!
# Changing the support radius of a fixed-first commutator word

One coordinate change works for every input and for every position
of the word. This keeps both the list of first entries and the constants
independent of the moving diffeomorphism.
-/

noncomputable section
namespace Critical.Calculus

open Equiv Metric Set
open scoped ContDiff commutatorElement

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R R₀ S : ℝ} {g f : Perm E}

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem conjugated_support {U V : Set E} (hm : MapsTo g U V)
    (hf : Shift.Supported U f) :
    Shift.Supported V (g*f*g⁻¹) := by
  intro x hx
  have hn : g.symm x ∉ U := fun h => hx (by simpa using hm h)
  rw [Perm.mul_apply, Perm.mul_apply]
  change g (f (g.symm x)) = x
  rw [hf _ hn, g.apply_symm_apply]

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem conjugated_fixed {U : Set E} (h : ∀ x ∈ U, g x = x)
    (hf : Shift.Supported U f) : g*f*g⁻¹ = f := by
  apply Perm.ext
  intro x
  by_cases hx : x ∈ U
  · have he : g.symm x = x := g.symm_apply_eq.mpr (h x hx).symm
    rw [Perm.mul_apply, Perm.mul_apply]
    change g (f (g.symm x)) = f x
    rw [he, h _ (hf.maps hx)]
  · have hm : MapsTo g U U := fun x h' => by rwa [h x h']
    exact (conjugated_support hm hf x hx).trans (hf x hx).symm

theorem actor_image (hg : Actor S g) (hf : Actor R₀ f)
    (hm : MapsTo g (closedBall (0:E) R₀) (closedBall 0 R)) :
    Actor R (g*f*g⁻¹) :=
  ⟨conjugated_support hm hf.supp,
    (hg.regular.comp hf.regular).comp hg.back,
    hg.regular.comp (hf.back.comp hg.back)⟩

theorem small_image [ProperSpace E] (r : ℕ) (hg : Actor S g)
    (hm : MapsTo g (closedBall (0:E) R₀) (closedBall 0 R)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : ℝ, a ≤ 1 → ∀ f : Perm E, Small r R₀ a f →
      Small r R (C*a) (g*f*g⁻¹) := by
  obtain ⟨C,hC,hb⟩ := (hg.mono (le_max_left S R₀)).conj_bound r
  refine ⟨C,hC,?_⟩
  intro a ha f hf
  have h := hb a ha f (hf.mono (le_max_right ..) le_rfl)
  exact ⟨conjugated_support hm hf.supp, h.regular, h.back, h.size⟩

/-- The change of coordinates fixes every input supported in the unit ball.
Its own supporting ball may be large. Every conjugated entry has support
in the smaller prescribed ball. -/
theorem compression (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (r : ℕ) (R₀ : ℝ) {R : ℝ} (hR : 1 < R) :
    ∃ (g : Perm E) (C : ℝ), 1 ≤ C ∧ Actor (max R₀ 1 + 1) g ∧
      (∀ f : Perm E, Shift.Supported (closedBall (0:E) 1) f → g*f*g⁻¹ = f) ∧
      (∀ f : Perm E, Actor R₀ f → Actor R (g*f*g⁻¹)) ∧
      ∀ a : ℝ, a ≤ 1 → ∀ f : Perm E, Small r R₀ a f →
        Small r R (C*a) (g*f*g⁻¹) := by
  obtain ⟨p,hp,hfix,_,hm⟩ := radialCompression E R₀ hR
  have hg : Actor (max R₀ 1 + 1) (p 1) :=
    ⟨fun x hx => hp.outside _ _ (by simpa [mem_closedBall] using hx),hp.regular 1,hp.back 1⟩
  have hmc := hm.mono_right ball_subset_closedBall
  obtain ⟨C,hC,hb⟩ := small_image r hg hmc
  exact ⟨p 1,C,hC,hg,fun f hf => conjugated_fixed
    (fun x hx => hfix 1 x (mem_closedBall_zero_iff.mp hx)) hf,
    fun f hf => actor_image hg hf hmc,hb⟩

variable {ι : Type*}

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem word_image (g : Perm E) (xs : List ι) (A B : ι → Perm E) :
    g * Word.word xs A B * g⁻¹ =
      Word.word xs (fun i => g*A i*g⁻¹) (fun i => g*B i*g⁻¹) := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [Word.word_cons, Word.word_cons, ← ih, commutatorElement_def, commutatorElement_def]
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

/-- A fixed list of actors still works after changing the radius.
The new list is chosen before the input and its moving factors. -/
theorem compressWord [FiniteDimensional ℝ E] (r : ℕ) (R₀ : ℝ) (hR : 1 < R)
    (xs : List ι) (A : ι → Perm E) (hA : ∀ i ∈ xs, Actor R₀ (A i)) :
    ∃ (A' : ι → Perm E) (C : ℝ), 1 ≤ C ∧ (∀ i ∈ xs, Actor R (A' i)) ∧
      ∀ (a : ℝ), a ≤ 1 → ∀ f : Perm E, Shift.Supported (closedBall (0:E) 1) f →
        (∃ B : ι → Perm E, (∀ i ∈ xs, Small r R₀ a (B i)) ∧ f = Word.word xs A B) →
        ∃ B' : ι → Perm E, (∀ i ∈ xs, Small r R (C*a) (B' i)) ∧ f = Word.word xs A' B' := by
  obtain ⟨g,C,hC,_,hf,ha,hb⟩ := compression E r R₀ hR
  refine ⟨fun i => g*A i*g⁻¹,C,hC,fun i hi => ha _ (hA i hi),?_⟩
  rintro a h₁ f h₂ ⟨B,hB,e⟩
  refine ⟨fun i => g*B i*g⁻¹,fun i hi => hb a h₁ _ (hB i hi),?_⟩
  rw [← word_image, ← e, hf _ h₂]

/-- The local fixed-first conclusion at one radius implies it at any
prescribed radius greater than one, with a positive new threshold. -/
theorem changeRadius [FiniteDimensional ℝ E] (r : ℕ) (R₀ : ℝ) (hR : 1 < R)
    (xs : List ι) (A : ι → Perm E) (hA : ∀ i ∈ xs, Actor R₀ (A i))
    {c B : ℝ} (hc : 0 < c) (hB : 0 < B)
    (hw : ∀ a : ℝ, 0 ≤ a → a ≤ c → ∀ f : Perm E, Small r 1 a f →
      ∃ u : ι → Perm E, (∀ i ∈ xs, Small r R₀ (B*a) (u i)) ∧ f = Word.word xs A u) :
    ∃ (A' : ι → Perm E) (c' B' : ℝ), 0 < c' ∧ 0 < B' ∧
      (∀ i ∈ xs, Actor R (A' i)) ∧
      ∀ a : ℝ, 0 ≤ a → a ≤ c' → ∀ f : Perm E, Small r 1 a f →
        ∃ u : ι → Perm E, (∀ i ∈ xs, Small r R (B'*a) (u i)) ∧ f = Word.word xs A' u := by
  obtain ⟨A',C,hC,hA',ht⟩ := compressWord r R₀ hR xs A hA
  refine ⟨A',min c (1/B),C*B,lt_min hc (one_div_pos.mpr hB),
    mul_pos (zero_lt_one.trans_le hC) hB,hA',?_⟩
  intro a ha h₁ f hf
  obtain ⟨h₂,h₃⟩ := le_min_iff.mp h₁
  have h₄ : B*a ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hB).mp h₃
  rw [mul_assoc]
  exact ht _ h₄ _ hf.supp (hw a ha h₂ f hf)

end Critical.Calculus
