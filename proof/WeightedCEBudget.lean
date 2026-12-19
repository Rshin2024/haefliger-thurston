import WeightedCEWords

/-!
# Finite loss budgets for total-complex trajectories

The hypothesis on h is local to a single polynomial word and a single
supported degree. Neither the number of outgoing labels nor the shift
bound has to be uniform over words. The finite geometric series uses
a uniform bound only over reachable labels.
-/

namespace HaefligerThurston.WeightedCE.Words
noncomputable section
open Grading

variable {M : Type} [LieRing M] [LieAlgebra ℚ M] {I O J : Submodule ℚ M}
  {L : ℤ → Type} [∀ b, LieRing (L b)] [∀ b, LieAlgebra ℚ (L b)]
  {P B : ∀ b, Submodule ℚ (L b)} {G : Grading M}
  {S : ∀ b, Semidirect (P b) (B b)} {Q : ∀ b, Preliminary I O J (B b)}
  {α : Type} {D : Words G S Q α}
  {j : α} {q k n : ℕ} {h : ∀ b, E (L b) →ₗ[ℚ] E (L b)}
  {f g : ∀ b, E (L b) →ₗ[ℚ] E M}

/-- A one-step bound for horizontal lifts. The marked input remains in
one of the supported slots. -/
def FiniteStep (D : Words G S Q α) (n : ℕ) (h : ∀ b, E (L b) →ₗ[ℚ] E (L b)) : Prop :=
  ∀ j q, D.deg j + (q+1) ≤ n →
    ∃ labels : Finset α, ∃ d : ℤ, 0 ≤ d ∧ (∀ l ∈ labels, D.deg l = D.deg j + 1) ∧
    ∀ b : ℤ, 1 ≤ b → ∀ r : ℤ, (d+1)*b ≤ r → ∀ w : ℤ, 0 ≤ w →
      ∀ z ∈ D.page b j q r w, h b z ∈ ⨆ l ∈ labels, D.page b l q (r-d*b) w

def Within (D : Words G S Q α) (j : α) (q k : ℕ)
    (f : ∀ b, E (L b) →ₗ[ℚ] E M) (C : ℤ) : Prop :=
  ∀ b : ℤ, 1 ≤ b → ∀ r : ℤ, C*b ≤ r → ∀ w : ℤ, 0 ≤ w →
    ∀ z ∈ D.page b j q r w, f b z ∈ accepted G k b w

def Safe (D : Words G S Q α) (j : α) (q k : ℕ) (f : ∀ b, E (L b) →ₗ[ℚ] E M) : Prop :=
  ∃ C : ℤ, 1 ≤ C ∧ Within D j q k f C

lemma Within.weaken {C C' : ℤ} (fC : Within D j q k f C) (le : C ≤ C') :
    Within D j q k f C' :=
  fun b hb r hr => fC b hb r ((mul_le_mul_of_nonneg_right le (by omega)).trans hr)

lemma uniform_on (s : Finset α) (good : ∀ l ∈ s, Safe D l q k f) :
    ∃ C : ℤ, 1 ≤ C ∧ ∀ l ∈ s, Within D l q k f C := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,le_rfl,by simp⟩
  | @insert l s hl ih =>
    obtain ⟨C,hC,a⟩ := good l (Finset.mem_insert_self _ _)
    obtain ⟨K,hK,u⟩ := ih (fun j hj => good j (Finset.mem_insert_of_mem hj))
    refine ⟨max C K,by omega,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|h'
    · exact a.weaken (le_max_left _ _)
    · exact (u j h').weaken (le_max_right _ _)

lemma Safe.add (a : Safe D j q k f) (b : Safe D j q k g) :
    Safe D j q k (fun t => f t + g t) := by
  obtain ⟨C,hC,u⟩ := a
  obtain ⟨K,hK,v⟩ := b
  refine ⟨max C K,by omega,?_⟩
  intro t ht r hr w hw z hz
  exact Submodule.add_mem _ (u.weaken (le_max_left _ _) _ ht _ hr _ hw _ hz)
    (v.weaken (le_max_right _ _) _ ht _ hr _ hw _ hz)

lemma Safe.congr (a : Safe D j q k f)
    (e : ∀ b, ∀ z ∈ bi (P b) (B b) (D.deg j) (q+1), f b z = g b z) : Safe D j q k g := by
  obtain ⟨C,hC,u⟩ := a
  refine ⟨C,hC,?_⟩
  intro b hb r hr w hw z hz
  rw [← e b z (D.page_bi hw hz)]
  exact u _ hb _ hr _ hw _ hz

lemma Safe.vertical (s : Safe D j q k f) :
    Safe D j (q+1) k (fun b => f b ∘ₗ (S b).ver) := by
  obtain ⟨C,hC,u⟩ := s
  refine ⟨C,hC,?_⟩
  intro b hb r hr w hw z hz
  have h0 := one_le_mul_of_one_le_of_one_le hC hb
  exact u b hb r hr w hw _ (D.page_vertical (by omega) hw hz)

lemma Safe.bottom (D : Words G S Q α) (j : α) (k : ℕ) (f : ∀ b, E (L b) →ₗ[ℚ] E M) :
    Safe D j 0 k (fun b => f b ∘ₗ (S b).ver) := by
  refine ⟨1,le_rfl,?_⟩
  intro b hb r hr w hw z hz
  rw [LinearMap.comp_apply,(S b).ver_bottom (D.page_bi hw hz),map_zero]
  exact Submodule.zero_mem _

lemma FiniteStep.before (step : FiniteStep D n h) (range : D.deg j+(q+1) ≤ n)
    (post : ∀ l, D.deg l = D.deg j+1 → Safe D l q k f) :
    Safe D j q k (fun b => f b ∘ₗ h b) := by
  obtain ⟨s,d,hd,weights,one⟩ := step j q range
  obtain ⟨C,hC,u⟩ := uniform_on s (fun l hl => post l (weights l hl))
  refine ⟨d+C,by omega,?_⟩
  intro b hb r hr w hw z hz
  have b0 : 0 ≤ b := by omega
  have d1 : (d+1)*b ≤ r := (mul_le_mul_of_nonneg_right (by omega : d+1 ≤ d+C) b0).trans hr
  have d2 : C*b ≤ r-d*b := by rw [add_mul] at hr; omega
  have m := one b hb r d1 w hw z hz
  refine show h b z ∈ (accepted G k b w).comap (f b) from ?_
  have a : (⨆ l ∈ s, D.page b l q (r-d*b) w) ≤ (accepted G k b w).comap (f b) := by
    refine iSup_le fun l => iSup_le fun hl => ?_
    exact fun y hy => u l hl b hb _ d2 w hw y hy
  exact a m

def out (Q : ∀ b, Preliminary I O J (B b)) (b : ℤ) :=
  (ExteriorAlgebra.map (Q b).cutoff).toLinearMap

lemma out_safe (D : Words G S Q α) (j : α) (q : ℕ) :
    Safe D j q (D.deg j+(q+1)) (out Q) := by
  refine ⟨1,le_rfl,?_⟩
  intro b hb r hr w hw z hz
  rw [one_mul] at hr
  exact D.page_out hb hr hw hz

end
end HaefligerThurston.WeightedCE.Words
