import InterpLift
import InterpProtect
import InterpCHAction
import InterpAction

/-!
# Polynomial interpolation over a characteristic-zero field

From static hypotheses on ordinary matrices we obtain separation on
the entire family of current-algebra actions, as a polynomial identity.
The theorem quantifies over all finite index types, including the
empty case. Nothing is assumed about specializing a family or
separating actions at lower numbers of variables.
-/

noncomputable section
namespace HaefligerThurston.Interpolation
open MvPolynomial

variable {k J n Γ W : Type} [Field k] [Fintype J] [DecidableEq J]
  [Fintype n] [DecidableEq n] [Fintype W] {L : ℕ}

lemma delta_zero (hL : 0 < L) (j : J) :
    specialize j 0 (delta k J L) = 0 := by
  unfold delta gate
  rw [map_mul,map_prod]
  refine mul_eq_zero_of_left ?_ _
  apply Finset.prod_eq_zero (Finset.mem_univ ((⟨0,hL⟩ : Fin L),j))
  simp [specialize]

omit [Fintype n] [DecidableEq n] in
lemma matrix_zero (hL : 0 < L) {V : Matrix n n (MvPolynomial J k)}
    (div : ∀ r s, delta k J L ∣ V r s) (j : J) : V.map (specialize j 0) = 0 := by
  ext r s
  obtain ⟨u,e⟩ := div r s
  rw [Matrix.map_apply, e, map_mul, delta_zero hL,zero_mul,Matrix.zero_apply]

variable [Nonempty W] [CharZero k] {c : W → k} {w : W → Fin L → Γ}
    {g : Γ → Option J → Matrix n n k} {χ : Γ → k}

lemma Static.from_smaller [Nonempty J] (h : Static g χ c w) (hL : 0 < L)
    (smaller : ∀ (j : J) (o : Option (Option (Other j))), CanSeparate (remove g j o) χ) :
    CanSeparate g χ := by
  intro S hc
  obtain ⟨T,hT,ht,protect⟩ := h.protect S hc
  have lifts := fun j o => lift_smaller g χ T ht j o (smaller j o)
  obtain ⟨V,hV,hd⟩ := delta_separator_of_specializations T L
    (fun j => lifts j none) (fun j => lifts j (some none))
    (fun j i ne => lifts j (some (some ⟨i,Ne.symm ne⟩)))
  have hw := protect V hV (matrix_zero hL hd)
  exact hT (separator_of_symmetric_action T (delta k J L) V (delta_symmetric k J L)
    hd hV (ht.symmetric_action hL c w V hV hw))

private theorem induction_on_size (n : Type) [Fintype n] [DecidableEq n] (hL : 0 < L)
    (χ : Γ → k) (c : W → k) (w : W → Fin L → Γ) (d : ℕ) :
    ∀ (U : Type) [Fintype U] [DecidableEq U] (g : Γ → Option U → Matrix n n k),
      Fintype.card U ≤ d → Static g χ c w → CanSeparate g χ := by
  induction d with
  | zero =>
    intro U inst _ g hu h
    have : IsEmpty U := Fintype.card_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hu)
    exact h.no_moving
  | succ d ih =>
    intro U inst _ g hu h
    cases isEmpty_or_nonempty U with
    | inl he => exact h.no_moving
    | inr hn =>
      apply h.from_smaller hL
      intro j o
      have hd : Fintype.card (Other j) < Fintype.card U := by
        apply Fintype.card_lt_of_injective_of_notMem (Subtype.val : Other j → U)
          Subtype.val_injective (b := j)
        rintro ⟨i,eq⟩
        exact i.property eq
      exact ih (Other j) _ (by omega) (h.restrict j o)

/-- The complete induction for interpolation. -/
theorem Static.interpolate (h : Static g χ c w) (hL : 0 < L) : CanSeparate g χ :=
  induction_on_size n hL χ c w (Fintype.card J) J g le_rfl h

end HaefligerThurston.Interpolation
