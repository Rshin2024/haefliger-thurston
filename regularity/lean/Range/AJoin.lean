import Range.AJoinDef

/-! # Right joins as compositions of elementary changes of address

A legal final position guarantees the intermediate positions are legal.
The reverse extensions are composed in the opposite order. -/

noncomputable section
namespace HTRange.A
open FiniteTransport

variable {p n d B : ℕ} {g : Grid p n d B}

private theorem maps_id (g : Grid p n d B) : Maps g id :=
  ⟨id, id, contDiff_id, contDiff_id, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩

private theorem maps_comp {f h : Addr p → Addr p} (hf : Maps g f) (hh : Maps g h)
    (hle : ∀ a, Legal B (h a) → Legal B a) : Maps g (h ∘ f) := by
  obtain ⟨F,G,hF,hG,hfg⟩ := hf
  obtain ⟨U,V,hU,hV,huv⟩ := hh
  refine ⟨U ∘ F, G ∘ V, hU.comp hF, hG.comp hV, ?_⟩
  intro a ha hha x hx
  have hm := hle (f a) hha
  obtain ⟨ef,eg⟩ := hfg a ha hm x hx
  obtain ⟨eu,ev⟩ := huv (f a) hm hha x hx
  exact ⟨(congrArg U ef).trans eu, (congrArg G ev).trans eg⟩

private def deepen (B k : ℕ) (a : Addr p) : Addr p :=
  (a.1 + k, fun i => B^k * a.2 i)

private theorem maps_deepen (hB : 4 ≤ B) (hu : Maps g (up B)) (k : ℕ) :
    Maps g (deepen B k) := by
  induction k with
  | zero =>
    rw [show deepen (p := p) B 0 = id by funext a; simp [deepen]]
    exact maps_id g
  | succ k ih =>
    have he : deepen (p := p) B (k+1) = up B ∘ deepen B k := by
      funext a
      simp [deepen, up, pow_succ', Nat.mul_assoc, Nat.add_assoc]
    rw [he]
    apply maps_comp ih hu
    intro a ha i
    have h : B * a.2 i ≤ B * B^a.1 := by simpa only [up, pow_succ'] using ha i
    exact Nat.le_of_mul_le_mul_left h (by omega)

private def advance (u : Fin p → ℕ) (a : Addr p) : Addr p :=
  (a.1, fun i => a.2 i + u i)

private theorem maps_advance (hi : ∀ i, Maps g (fun a => inc a i)) (u : Fin p → ℕ) :
    Maps g (advance u) := by
  induction u using (measure (fun v : Fin p → ℕ => ∑ i, v i)).wf.induction with
  | h u ih =>
    by_cases h0 : ∀ i, u i = 0
    · rw [show advance u = id by funext a; simp [advance,h0]]
      exact maps_id g
    obtain ⟨i,hi0⟩ := not_forall.mp h0
    let v := Function.update u i (u i - 1)
    have hs : ∑ j, v j < ∑ j, u j := by
      apply Finset.sum_lt_sum
      · intro j _
        by_cases hj : j = i
        · subst j
          simp [v]
        simp [v,hj]
      · refine ⟨i, Finset.mem_univ i, ?_⟩
        simp only [v,Function.update_self]
        omega
    have he : advance u = (fun a => inc a i) ∘ advance v := by
      funext a
      refine Prod.ext rfl ?_
      funext j
      by_cases hj : j = i
      · subst j
        simp only [Function.comp_apply, advance, inc, v, Function.update_self]
        omega
      simp [advance,inc,v,hj]
    rw [he]
    apply maps_comp (ih v hs) (hi i)
    intro a ha j
    by_cases hj : j = i
    · subst j
      have h := ha i
      simp only [inc,Function.update_self] at h
      exact (Nat.le_succ _).trans h
    simpa only [inc, Function.update_of_ne hj] using ha j

theorem maps_join (hB : 4 ≤ B) (hu : Maps g (up B))
    (hi : ∀ i, Maps g (fun a => inc a i)) (w : Addr p) :
    Maps g (fun a => join B a w) := by
  change Maps g (advance w.2 ∘ deepen B w.1)
  apply maps_comp (maps_deepen hB hu w.1) (maps_advance hi w.2)
  intro a h i
  exact (Nat.le_add_right (a.2 i) (w.2 i)).trans (h i)

end HTRange.A
