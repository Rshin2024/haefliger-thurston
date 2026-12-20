import WeightedCEPartition
import WeightedCEBalls

/-!
# Supports in a finite metric atlas

The geometric data are support monotonicity, a finite partition of unity,
cutoffs splitting fields over separated balls, commutation on disjoint
supports, and single-ball contractions. This file constructs disjoint-union
contractions and tracks the uniform support radius.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open Balls

variable {X ι L : Type} [PseudoMetricSpace X] [Fintype ι] [DecidableEq ι]
  [LieRing L] [LieAlgebra ℚ L] {δ r : ℝ} {n p : ℕ}

structure Atlas (X ι L : Type) [PseudoMetricSpace X] [Fintype ι] [DecidableEq ι]
    [LieRing L] [LieAlgebra ℚ L] (δ : ℝ) (n : ℕ) where
  V : Set X → Submodule ℚ L
  mono : Monotone V
  stable : ∀ S, Stable (V S)
  empty : V ∅ = ⊥
  full : V Set.univ = ⊤
  commute : ∀ S T, Disjoint S T → Distant (V S) (V T)
  c : ι → X
  positive : 0 < δ
  part : Partition ι L
  localize : ∀ i x, part.θ i x ∈ V (region c {i} δ)
  inactive : ∀ i S, (¬∃ y ∈ S, dist y (c i) ≤ δ) → ∀ x ∈ V S, part.θ i x = 0
  split : ∀ i K r, 0 < r → i ∉ K → Far c (insert i K) r → ∃ θ : L →ₗ[ℚ] L,
      (∀ x ∈ V (region c {i} r), θ x = x) ∧
      (∀ x ∈ V (region c K r), θ x = 0) ∧
      (∀ x ∈ V (region c (insert i K) r), θ x ∈ V (region c {i} r) ∧
        x-θ x ∈ V (region c K r))
  ball : ∀ i r, 0 < r → r ≤ radius δ n →
    ∃ H, ContractsOn (V (region c {i} r)) (V (region c {i} (2*r))) n H

namespace Atlas
variable (A : Atlas X ι L δ n)

abbrev Vb (K : Finset ι) (r : ℝ) := A.V (region A.c K r)

lemma single_le {K : Finset ι} {i : ι} (hi : i ∈ K) (r : ℝ) : A.Vb {i} r ≤ A.Vb K r :=
  A.mono (region_mono _ (Finset.singleton_subset_iff.mpr hi) le_rfl)

lemma Vb_mono {K J : Finset ι} {s : ℝ} (h : K ⊆ J) (e : r ≤ s) : A.Vb K r ≤ A.Vb J s :=
  A.mono (region_mono _ h e)

lemma Vb_empty (r : ℝ) : A.Vb ∅ r = ⊥ := by
  have e : region A.c ∅ r = ∅ := by ext x; simp [region]
  rw [Vb,e,A.empty]

lemma far_double {K : Finset ι} {i : ι} (hr : 0 < r) (hi : i ∉ K)
    (hf : Far A.c (insert i K) r) :
    Distant (A.Vb {i} (2*r)) (A.Vb K r) := by
  apply A.commute
  rw [Set.disjoint_left]
  rintro x ⟨j,hj,hx⟩ ⟨l,hl,hlx⟩
  obtain rfl := Finset.mem_singleton.mp hj
  have hne : j ≠ l := by intro e; subst j; exact hi hl
  have e := hf j (Finset.mem_insert_self _ _) l (Finset.mem_insert_of_mem hl) hne
  linarith [dist_triangle_left (A.c j) (A.c l) x]

theorem separated (K : Finset ι) (hr : 0 < r) (hr' : r ≤ radius δ n) (hf : Far A.c K r) :
    ∃ H, ContractsOn (A.Vb K r) (A.Vb K (2*r)) n H := by
  induction K using Finset.induction_on with
  | empty =>
    rw [A.Vb_empty]
    exact ⟨0,trivial_contracts _ _⟩
  | @insert i K hi ih =>
    have small : Far A.c K r :=
      fun j hj l hl => hf j (Finset.mem_insert_of_mem hj) l (Finset.mem_insert_of_mem hl)
    obtain ⟨G,hG⟩ := ih small
    obtain ⟨H,hH⟩ := A.ball i r hr hr'
    obtain ⟨θ,h1,h2,hs⟩ := A.split i K r hr hi hf
    have ins : A.Vb (insert i K) r ≤ A.Vb {i} r ⊔ A.Vb K r := by
      intro x hx
      obtain ⟨u,v⟩ := hs x hx
      exact Submodule.mem_sup.mpr ⟨_,u,_,v,add_sub_cancel _ _⟩
    have out : A.Vb {i} (2*r) ⊔ A.Vb K (2*r) ≤ A.Vb (insert i K) (2*r) :=
      sup_le (A.single_le (Finset.mem_insert_self _ _) _) (A.Vb_mono (Finset.subset_insert _ _) le_rfl)
    have ch := combine_contracts h1 h2 (A.stable _) (A.stable _) (A.far_double hr hi hf)
      (A.Vb_mono (Finset.Subset.refl _) (by linarith : r ≤ 2*r))
      (A.Vb_mono (Finset.Subset.refl _) (by linarith : r ≤ 2*r)) hH hG
    exact ⟨_,restrict_contracts ins out ch⟩

def Active (K : Finset ι) (S : Set X) := ∀ i ∈ K, ∃ y ∈ S, dist y (A.c i) ≤ δ

theorem covering (hp : p+1 ≤ n) (K : Finset ι) :
    ∃ H : E L →ₗ[ℚ] E L, K.card ≤ p+1 →
      ∀ z ∈ W (A.Vb K (δ+radius δ p)) (p+1),
      d z = 0 → d (H z) = z ∧
        ∀ S, A.Active K S → H z ∈ W (A.V (grow S (radius δ (p+1)))) (p+2) := by
  by_cases hk : K.card ≤ p+1
  · have hr := radius_nonneg A.positive p
    obtain ⟨J,hJ,R,hR,le,far,cov⟩ := coalesce A.c (add_pos_of_pos_of_nonneg A.positive hr) p hk
    obtain ⟨b1,b2⟩ := radius_bounds A.positive le hR
    obtain ⟨H,hH⟩ := A.separated J hR (b1.trans (radius_mono A.positive hp)) far
    refine ⟨H,?_⟩
    intro _ z hz hdz
    obtain ⟨e,m⟩ := hH (p+1) (by omega) hp _ (W_mono (A.mono cov) hz)
    rw [hdz,map_zero,add_zero] at e
    exact ⟨e,fun _ h => W_mono (A.mono (cover_grow h hJ b2)) m⟩
  · exact ⟨0,fun h => (hk h).elim⟩

theorem piece_control {S : Set X} {z : E L} (K : Finset ι) (hz : z ∈ W (A.V S) p) :
    A.part.piece K z ∈ W (A.Vb K δ) p ∧
      (A.part.piece K z ≠ 0 → K.card ≤ p ∧ A.Active K S) := by
  exact A.part.piece_control K hz (fun i => ∃ y ∈ S, dist y (A.c i) ≤ δ)
    (fun i hi x _ => A.single_le hi _ (A.localize i x)) (fun i => A.inactive i S)

end Atlas
end
end HaefligerThurston.WeightedCE
