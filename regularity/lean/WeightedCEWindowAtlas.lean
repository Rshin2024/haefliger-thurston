import WeightedCEWindowSplit

/-!
# Weighted local-to-global reduction over finite charts

Only single balls and linear cutoff properties are inputs. Uniformity
for all the finite covers used at a given degree follows by a maximum.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open Balls Grading

variable {X ι L : Type} [PseudoMetricSpace X] [Fintype ι] [DecidableEq ι]
  [LieRing L] [LieAlgebra ℚ L] {δ r : ℝ} {n p : ℕ} {G : Grading L}
  {A : Atlas X ι L δ n}

/-- The partition and the splitting cutoffs are graded. The single-ball
homotopy works for all widths at once, with a loss depending on the
chosen ball. -/
structure WeightedAtlas (A : Atlas X ι L δ n) (G : Grading L) : Prop where
  part : ∀ i, G.Graded (A.part.θ i)
  split : ∀ i K r, 0 < r → i ∉ K → Far A.c (insert i K) r → ∃ θ : L →ₗ[ℚ] L,
    G.Graded θ ∧ (∀ x ∈ A.Vb {i} r, θ x = x) ∧ (∀ x ∈ A.Vb K r, θ x = 0) ∧
    (∀ x ∈ A.Vb (insert i K) r, θ x ∈ A.Vb {i} r ∧ x-θ x ∈ A.Vb K r)
  ball : ∀ i r, 0 < r → r ≤ radius δ n → ∃ C : ℤ, 1 ≤ C ∧
    ∀ b : ℤ, 1 ≤ b → ∃ H, ContractsOn (A.Vb {i} r) (A.Vb {i} (2*r)) n H ∧
      Window G (C*b) b n H

namespace WeightedAtlas
variable (T : WeightedAtlas A G)

include T in
theorem separated (K : Finset ι) (hr : 0 < r) (hr' : r ≤ radius δ n) (hf : Far A.c K r) :
    ∃ C : ℤ, 1 ≤ C ∧ ∀ b : ℤ, 1 ≤ b → ∃ H,
      ContractsOn (A.Vb K r) (A.Vb K (2*r)) n H ∧ Window G (C*b) b n H := by
  induction K using Finset.induction_on with
  | empty =>
    rw [A.Vb_empty]
    exact ⟨1,le_rfl,fun b _ => ⟨0,trivial_contracts _ _,Window.zero⟩⟩
  | @insert i K hi ih =>
    have small : Far A.c K r :=
      fun j hj l hl => hf j (Finset.mem_insert_of_mem hj) l (Finset.mem_insert_of_mem hl)
    obtain ⟨D,hD,f⟩ := ih small
    obtain ⟨C,hC,g⟩ := T.ball i r hr hr'
    obtain ⟨θ,ht,h1,h2,hs⟩ := T.split i K r hr hi hf
    have ins : A.Vb (insert i K) r ≤ A.Vb {i} r ⊔ A.Vb K r := by
      intro x hx
      obtain ⟨u,v⟩ := hs x hx
      exact Submodule.mem_sup.mpr ⟨_,u,_,v,add_sub_cancel _ _⟩
    have out : A.Vb {i} (2*r) ⊔ A.Vb K (2*r) ≤ A.Vb (insert i K) (2*r) :=
      sup_le (A.single_le (Finset.mem_insert_self _ _) _) (A.Vb_mono (Finset.subset_insert _ _) le_rfl)
    refine ⟨max C D,by omega,?_⟩
    intro b hb
    obtain ⟨H,hH,wH⟩ := g b hb
    obtain ⟨F,hF,wF⟩ := f b hb
    have ch := combine_contracts h1 h2 (A.stable _) (A.stable _) (A.far_double hr hi hf)
      (A.Vb_mono (Finset.Subset.refl _) (by linarith : r ≤ 2*r))
      (A.Vb_mono (Finset.Subset.refl _) (by linarith : r ≤ 2*r)) hH hF
    have h0 : 0 ≤ b := by omega
    have a := wH.source (mul_le_mul_of_nonneg_right (le_max_left C D) h0)
    have d := wF.source (mul_le_mul_of_nonneg_right (le_max_right C D) h0)
    exact ⟨_,restrict_contracts ins out ch,a.combined ht (le_mul_of_one_le_left h0 (by omega)) d⟩

def Fills (A : Atlas X ι L δ n) (p : ℕ) (K : Finset ι) (H : E L →ₗ[ℚ] E L) : Prop :=
  K.card ≤ p+1 → ∀ z ∈ W (A.Vb K (δ+radius δ p)) (p+1),
    d z = 0 → d (H z) = z ∧
      ∀ S, A.Active K S → H z ∈ W (A.V (grow S (radius δ (p+1)))) (p+2)

include T in
theorem covering (hp : p+1 ≤ n) (K : Finset ι) :
    ∃ C : ℤ, 1 ≤ C ∧ ∀ b : ℤ, 1 ≤ b → ∃ H, Fills A p K H ∧ Window G (C*b) b n H := by
  by_cases hk : K.card ≤ p+1
  · have hr := radius_nonneg A.positive p
    obtain ⟨J,hJ,R,hR,le,far,cov⟩ := coalesce A.c (add_pos_of_pos_of_nonneg A.positive hr) p hk
    obtain ⟨b1,b2⟩ := radius_bounds A.positive le hR
    obtain ⟨C,hC,h⟩ := T.separated J hR (b1.trans (radius_mono A.positive hp)) far
    refine ⟨C,hC,?_⟩
    intro b hb
    obtain ⟨H,hH,w⟩ := h b hb
    refine ⟨H,?_,w⟩
    intro _ z hz hdz
    obtain ⟨e,m⟩ := hH (p+1) (by omega) hp _ (W_mono (A.mono cov) hz)
    rw [hdz,map_zero,add_zero] at e
    exact ⟨e,fun _ h => W_mono (A.mono (cover_grow h hJ b2)) m⟩
  · exact ⟨1,le_rfl,fun _ _ => ⟨0,fun h => (hk h).elim,Window.zero⟩⟩

include T in
theorem uniform (hp : p+1 ≤ n) :
    ∃ C : ℤ, 1 ≤ C ∧ ∀ b : ℤ, 1 ≤ b → ∃ J : Finset ι → E L →ₗ[ℚ] E L,
      ∀ K, Fills A p K (J K) ∧ Window G (C*b) b n (J K) := by
  choose K hK f using T.covering hp
  obtain ⟨s,_,maximal⟩ := Finset.exists_max_image Finset.univ K Finset.univ_nonempty
  refine ⟨K s,hK s,?_⟩
  intro b hb
  choose J hJ wJ using fun i => f i b hb
  exact ⟨J,fun i => ⟨hJ i,(wJ i).source
    (mul_le_mul_of_nonneg_right (maximal i (Finset.mem_univ _)) (by omega))⟩⟩

end WeightedAtlas
end
end HaefligerThurston.WeightedCE
