import Orbit.BTransport

/-! Values of the determinant cup on flat letters and ordered commuting witnesses. -/

noncomputable section
namespace HTOrbit.B.Test
open scoped Classical

variable {d : Shape} {G : Type} [Group G] {F : I d → G} {flatG : G → Prop}
    (T : Test (d := d) F flatG)

private theorem silent_term (b : I d → G) (i : I d)
    (hz : ∀ x, T.W (b i) i x = 0) (x : T.Q) :
    T.term b x = 0 := by
  have e : suffix b i.val = b i * suffix b (i.val + 1) := by
    rw [suffix, dite_eq_left i.isLt]
  unfold term
  refine detCup_zero _ (i := i) ?_
  rw [e, T.law, hz, transport_zero, add_zero, sub_self]

/-- A flat letter has zero increment in the slot where it occurs. -/
theorem cup_zero (b : I d → G) (h : ∃ i, flatG (b i)) : T.cup b = 0 := by
  obtain ⟨i,hi⟩ := h
  simp only [cup, T.silent_term b i (T.zero _ hi i), tsum_zero]

private theorem one_zero (i : I d) (x : T.Q) : T.W 1 i x = 0 := by
  obtain ⟨j,hji⟩ : ∃ j : I d, j ≠ i := by
    by_cases h : i = 0
    · subst i
      have hn := d.two
      exact ⟨⟨1, by omega⟩, fun he => by
        have hv := congrArg Fin.val he
        simp at hv⟩
    exact ⟨0,Ne.symm h⟩
  have hw := T.law (F j) 1 i x
  simp [T.hit, hji, transport_zero] at hw
  exact hw.symm

/-- All later letters commute with the current one and vanish in its color. -/
private theorem later (h : ∀ i j, F i * F j = F j * F i)
    (i : I d) (a : ℕ) (ha : i.val < a) :
    F i * suffix F a = suffix F a * F i ∧ ∀ x, T.W (suffix F a) i x = 0 := by
  by_cases hn : a < d.n
  · have ih := later h i (a+1) (by omega)
    have hne : (⟨a,hn⟩ : I d) ≠ i := by
      intro he
      have hv : a = i.val := congrArg Fin.val he
      omega
    rw [suffix, dite_eq_left hn]
    constructor
    · rw [← mul_assoc, h i _, mul_assoc, ih.1, ← mul_assoc]
    · intro x
      rw [T.law, ih.2, T.hit, ite_eq_right hne, transport_zero, add_zero]
  · rw [suffix, dite_eq_right hn, mul_one, one_mul]
    exact ⟨rfl, T.one_zero i⟩
termination_by d.n - a
decreasing_by omega

private theorem ordered_row (h : ∀ i j, F i * F j = F j * F i) (x : T.Q) (i : I d) :
    T.W (suffix F i.val) i x - T.W (suffix F (i.val + 1)) i x =
      T.b x • axis (d := d) i := by
  obtain ⟨hc,hz⟩ := T.later h i (i.val+1) (Nat.lt_succ_self _)
  have e : suffix F i.val = F i * suffix F (i.val + 1) := by
    rw [suffix, dite_eq_left i.isLt]
  rw [e, hc, T.law, hz, hz, transport_zero, add_zero, sub_zero, T.hit, ite_eq_left rfl]

/-- Only the ordered product contributes, with the full mass of the selected column. -/
theorem cup_perm (h : ∀ i j, F i * F j = F j * F i)
    (σ : Equiv.Perm (I d)) :
    T.cup (F ∘ σ) = if σ = 1 then ∑' x, (T.b x)^d.n else 0 := by
  by_cases he : σ = 1
  · rw [ite_eq_left he, he, show F ∘ (1 : Equiv.Perm (I d)) = F from rfl]
    apply tsum_congr
    intro x
    have e := funext (T.ordered_row h x)
    rw [term, e, detCup_smul, detCup_axis, mul_one]
  rw [ite_eq_right he]
  obtain ⟨i,hi⟩ : ∃ i, σ i ≠ i := by
    by_contra! hh
    exact he (Equiv.ext hh)
  have hz (x : T.Q) : T.W ((F ∘ σ) i) i x = 0 := by
    rw [Function.comp_apply, T.hit, ite_eq_right hi]
  simp only [cup, T.silent_term (F ∘ σ) i hz, tsum_zero]

end HTOrbit.B.Test
