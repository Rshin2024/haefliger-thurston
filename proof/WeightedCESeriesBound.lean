import WeightedCEBudget

/-! Precision control of the geometric series from single-row bounds. -/

namespace HaefligerThurston.WeightedCE.Words
noncomputable section
open Grading

variable {M : Type} [LieRing M] [LieAlgebra ℚ M] {I O J : Submodule ℚ M}
  {L : ℤ → Type} [∀ b, LieRing (L b)] [∀ b, LieAlgebra ℚ (L b)]
  {P B : ∀ b, Submodule ℚ (L b)} {G : Grading M}
  {S : ∀ b, Semidirect (P b) (B b)} {Q : ∀ b, Preliminary I O J (B b)}
  {α : Type} {D : Words G S Q α}
  {j : α} {q k n : ℕ} {h : ∀ b, E (L b) →ₗ[ℚ] E (L b)}
  {f : ∀ b, E (L b) →ₗ[ℚ] E M}

lemma Safe.neg (a : Safe D j q k f) : Safe D j q k (fun t => -f t) := by
  obtain ⟨C,hC,u⟩ := a
  exact ⟨C,hC,fun b hb r hr w hw z hz => Submodule.neg_mem _ (u b hb r hr w hw z hz)⟩

def afterSeries (Q : ∀ b, Preliminary I O J (B b))
    (h : ∀ b, E (L b) →ₗ[ℚ] E (L b)) (m : ℕ) (b : ℤ) :=
  out Q b ∘ₗ series (h b) m

theorem series_safe (step : FiniteStep D n h) (hor : ∀ b, Horizontal (S b) n (h b))
    (m : ℕ) (range : D.deg j+(q+1) ≤ n) :
    Safe D j q (D.deg j+(q+1)+1) (afterSeries Q h m) := by
  induction m generalizing j q with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro b hb r hr w hw z hz
    rw [afterSeries,LinearMap.comp_apply,series,LinearMap.zero_apply,map_zero]
    exact Submodule.zero_mem _
  | succ m ih =>
    have first : Safe D j q (D.deg j+(q+1)+1) (fun b => out Q b ∘ₗ h b) := by
      refine step.before range ?_
      intro l hl
      rw [show D.deg j+(q+1)+1 = D.deg l+(q+1) by omega]
      exact D.out_safe l q
    have hv : Safe D j q (D.deg j+(q+1)+1)
        (fun b => (afterSeries Q h m b ∘ₗ (S b).ver) ∘ₗ h b) := by
      refine step.before range ?_
      intro l hl
      cases q with
      | zero => exact Safe.bottom _ _ _ _
      | succ q =>
        rw [show D.deg j+(q+1+1)+1 = D.deg l+(q+1)+1 by omega]
        exact (ih (j := l) (q := q) (by omega)).vertical
    have vh : Safe D j q (D.deg j+(q+1)+1)
        (fun b => (afterSeries Q h m b ∘ₗ h b) ∘ₗ (S b).ver) := by
      cases q with
      | zero => exact Safe.bottom _ _ _ _
      | succ q =>
        apply Safe.vertical
        refine step.before (by omega) ?_
        intro l hl
        rw [show D.deg j+(q+1+1)+1 = D.deg l+(q+1)+1 by omega]
        exact ih (j := l) (q := q) (by omega)
    refine (first.add (hv.add vh).neg).congr ?_
    intro b z hz
    simp only [afterSeries,LinearMap.add_apply,LinearMap.neg_apply,LinearMap.comp_apply]
    rw [series,LinearMap.add_apply,LinearMap.comp_apply,(hor b).remainder range hz]
    simp only [map_add,map_neg]

/-- A marked input estimate for the full uncorrected operator. -/
def RawBound (G : Grading M) (C : ℤ) (k : ℕ) (H : ℤ → E M →ₗ[ℚ] E M) : Prop :=
  ∀ b : ℤ, 1 ≤ b → ∀ w : ℤ, 0 ≤ w →
    ∀ z ∈ markedIn (G.lower (C*b+w)) (G.lower (C*b)) k, H b z ∈ accepted G (k+2) b w

variable {R : Family S n} (f : R.Choices)

theorem uniform_raw (step : FiniteStep D n (R.horizontal f)) :
    ∃ C : ℤ, 1 ≤ C ∧ ∀ k < n, RawBound G C k (fun b => (Q b).raw (R.total f b)) := by
  have each (k : ℕ) : ∃ C : ℤ, 1 ≤ C ∧ (k < n → Within D D.empty k (k+2)
      (afterSeries Q (R.horizontal f) n) C) := by
    by_cases h : k < n
    · have e := series_safe (j := D.empty) (q := k) step (R.horizontal_id f) n
        (by rw [D.deg_empty]; omega)
      rw [D.deg_empty,Nat.zero_add] at e
      obtain ⟨C,hC,a⟩ := e
      exact ⟨C,hC,fun _ => a⟩
    · exact ⟨1,le_rfl,fun e => (h e).elim⟩
  choose c hc g using each
  obtain ⟨p,_,hmax⟩ := Finset.exists_max_image (Finset.range (n+1)) c
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  refine ⟨c p,hc p,?_⟩
  intro k hk b hb w hw z hz
  have q := (g k hk).weaken (hmax k (Finset.mem_range.mpr (by omega)))
  exact q b hb _ le_rfl w hw _ (D.page_start hb hz)

end
end HaefligerThurston.WeightedCE.Words
