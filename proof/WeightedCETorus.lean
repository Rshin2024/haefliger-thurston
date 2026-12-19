import WeightedCEAtlas

/-!
# Globalizing the local contractions on a metric atlas

This is the algebraic partition step of torus.tex. The partition
operators do not have to commute with d. Each projected word v is
replaced by v − H(dv) before the relevant local homotopy is applied.
The result is a single operator on the exterior algebra, with a support
estimate in every degree.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open Balls

variable {X ι L : Type} [PseudoMetricSpace X] [Fintype ι] [DecidableEq ι]
  [LieRing L] [LieAlgebra ℚ L] {δ : ℝ} {n p k : ℕ}

def verticalOnly (L : Type) [LieRing L] [LieAlgebra ℚ L] :
    Semidirect (⊥ : Submodule ℚ L) ⊤ where
  proj := LinearMap.id
  land := by simp
  rest := by simp
  onB := by simp
  onP := by simp
  closed := by simp
  ideal := stable_top

def overwrite (k : ℕ) (H F : E L →ₗ[ℚ] E L) :=
  H + (F-H) ∘ₗ (verticalOnly L).extract k

lemma overwrite_on {u : E L} (H F : E L →ₗ[ℚ] E L) (hu : u ∈ W ⊤ k) :
    overwrite k H F u = F u := by
  have h : u ∈ bi ⊥ ⊤ 0 k := by rwa [bi_zero]
  rw [overwrite,LinearMap.add_apply,LinearMap.comp_apply,(verticalOnly L).extract_bi h,
      ite_eq_left rfl,LinearMap.sub_apply,add_sub_cancel]

lemma overwrite_off {u : E L} (H F : E L →ₗ[ℚ] E L) (hu : u ∈ W ⊤ p) (hne : k ≠ p) :
    overwrite k H F u = H u := by
  have h : u ∈ bi ⊥ ⊤ 0 p := by rwa [bi_zero]
  rw [overwrite,LinearMap.add_apply,LinearMap.comp_apply,(verticalOnly L).extract_bi h,
      ite_eq_right hne,map_zero,add_zero]

namespace Atlas

variable (A : Atlas X ι L δ n)

def Localized (p : ℕ) (H : E L →ₗ[ℚ] E L) : Prop :=
  ∀ k, 1 ≤ k → k ≤ p → ∀ S, ∀ z ∈ W (A.V S) k,
    d (H z) + H (d z) = z ∧ H z ∈ W (A.V (grow S (radius δ k))) (k+1)

variable {A} {H F : E L →ₗ[ℚ] E L}

lemma Localized.global (h : A.Localized p H) : ContractsOn ⊤ ⊤ p H := by
  intro k hk hp z hz
  obtain ⟨e,m⟩ := h k hk hp Set.univ z (by rwa [A.full])
  exact ⟨e,W_mono le_top m⟩

lemma Localized.cycle (h : A.Localized p H) {K : Finset ι} {u : E L}
    (hu : u ∈ W (A.Vb K δ) (p+1)) :
    d (u - H (d u)) = 0 ∧ u - H (d u) ∈ W (A.Vb K (δ+radius δ p)) (p+1) := by
  have hr := radius_nonneg A.positive p
  have m := W_mono (A.Vb_mono (Finset.Subset.refl K)
    (le_add_of_nonneg_right hr : δ ≤ δ+radius δ p)) hu
  by_cases e : p=0
  · subst p
    rw [d_one_mem hu,map_zero,sub_zero]
    exact ⟨d_one_mem hu,m⟩
  · obtain ⟨a,b⟩ := h p (by omega) le_rfl _ _ (d_mem (A.stable _) hu)
    rw [d_sq,map_zero,add_zero] at a
    exact ⟨by rw [map_sub,a,sub_self],
      Submodule.sub_mem _ m (W_mono (A.mono (grow_region _ _ _ _)) b)⟩

lemma Localized.extend (h : A.Localized p H)
    (f : ∀ S, ∀ z ∈ W (A.V S) (p+1),
      d (F z) + H (d z) = z ∧ F z ∈ W (A.V (grow S (radius δ (p+1)))) (p+2)) :
    A.Localized (p+1) (overwrite (p+1) H F) := by
  intro k hk hp S z hz
  have hdz : overwrite (p+1) H F (d z) = H (d z) := by
    cases k with
    | zero => omega
    | succ k =>
      exact overwrite_off H F (W_mono le_top (d_mem (A.stable _) hz)) (by omega)
  rw [hdz]
  rcases Nat.eq_or_lt_of_le hp with rfl|hlt
  · rw [overwrite_on H F (W_mono le_top hz)]
    exact f S z hz
  · rw [overwrite_off H F (W_mono le_top hz) (by omega)]
    exact h k hk (by omega) S z hz

theorem Localized.next (h : A.Localized p H) (hp : p+1 ≤ n) :
    ∃ H', A.Localized (p+1) H' := by
  choose J hJ using A.covering hp
  let repair := (LinearMap.id : E L →ₗ[ℚ] E L) - H ∘ₗ d
  let term (K : Finset ι) := J K ∘ₗ repair ∘ₗ A.part.piece K
  let F := ∑ K, term K
  refine ⟨overwrite (p+1) H F,h.extend ?_⟩
  intro S z hz
  have each (K : Finset ι) : d (term K z) = repair (A.part.piece K z) ∧
      term K z ∈ W (A.V (grow S (radius δ (p+1)))) (p+2) := by
    obtain ⟨m,lim⟩ := A.piece_control K hz
    by_cases e : A.part.piece K z = 0
    · simp [term,e]
    obtain ⟨size,act⟩ := lim e
    obtain ⟨cy,supp⟩ := h.cycle m
    obtain ⟨eq,mem⟩ := hJ K size _ supp cy
    exact ⟨eq,mem S act⟩
  unfold F
  rw [LinearMap.sum_apply,map_sum]
  constructor
  · simp only [(fun K => (each K).1),← map_sum,A.part.piece_sum]
    change z - H (d z) + H (d z) = z
    exact sub_add_cancel _ _
  · exact Submodule.sum_mem _ (fun K _ => (each K).2)

variable (A)

theorem local_to_global : ∃ H, A.Localized n H := by
  suffices aux : ∀ p ≤ n, ∃ H, A.Localized p H from aux n le_rfl
  intro p
  induction p with
  | zero =>
    intro _
    refine ⟨0,?_⟩
    intro k hk hp; omega
  | succ p ih =>
    intro hp
    obtain ⟨H,h⟩ := ih (by omega)
    exact h.next hp

include A in
theorem torus_contraction : ∃ H : E L →ₗ[ℚ] E L, ContractsOn ⊤ ⊤ n H := by
  obtain ⟨H,h⟩ := A.local_to_global
  exact ⟨H,h.global⟩

end Atlas
end
end HaefligerThurston.WeightedCE
