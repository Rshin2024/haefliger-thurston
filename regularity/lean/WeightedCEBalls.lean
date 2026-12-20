import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite ball-merging algorithm

Enlarge all remaining balls uniformly after deleting one center in
a colliding pair. This gives exactly the same worst-case factor 7^(p−1)
as the variable-radius algorithm. Distances are measured in an arbitrary
pseudometric space. Repeated centers are allowed.
-/

namespace HaefligerThurston.WeightedCE.Balls
noncomputable section

variable {X ι : Type} [PseudoMetricSpace X] {c : ι → X} {K J : Finset ι}
  {r s δ : ℝ} {S : Set X}

def region (c : ι → X) (K : Finset ι) (r : ℝ) : Set X :=
  {x | ∃ i ∈ K, dist x (c i) ≤ r}

def grow (S : Set X) (r : ℝ) : Set X := {x | ∃ y ∈ S, dist x y ≤ r}

def Far (c : ι → X) (K : Finset ι) (r : ℝ) : Prop :=
  ∀ i ∈ K, ∀ j ∈ K, i ≠ j → 6*r < dist (c i) (c j)

lemma region_mono (c : ι → X) (h : K ⊆ J) (e : r ≤ s) : region c K r ⊆ region c J s := by
  rintro x ⟨i,hi,d⟩
  exact ⟨i,h hi,d.trans e⟩

lemma grow_mono (h : S ⊆ grow S r) (e : r ≤ s) : S ⊆ grow S s := by
  intro x hx
  obtain ⟨y,hy,d⟩ := h hx
  exact ⟨y,hy,d.trans e⟩

lemma grow_self (S : Set X) (h : 0 ≤ r) : S ⊆ grow S r :=
  fun x hx => ⟨x,hx,(dist_self x).le.trans h⟩

lemma grow_region (c : ι → X) (K : Finset ι) (r s : ℝ) :
    grow (region c K r) s ⊆ region c K (r+s) := by
  rintro x ⟨y,⟨i,hi,hy⟩,hx⟩
  exact ⟨i,hi,by linarith [dist_triangle x y (c i)]⟩

lemma cover_grow (active : ∀ i ∈ K, ∃ y ∈ S, dist y (c i) ≤ δ) (sub : J ⊆ K)
    (h : r+δ ≤ s) : region c J r ⊆ grow S s := by
  rintro x ⟨i,hi,hx⟩
  obtain ⟨y,hy,hc⟩ := active i (sub hi)
  exact ⟨y,hy,by linarith [dist_triangle_right x y (c i)]⟩

theorem merge [DecidableEq ι] (hr : 0 < r) {i j : ι}
    (hi : i ∈ K) (hne : i ≠ j) (h : dist (c i) (c j) ≤ 6*r) :
    region c K r ⊆ region c (K.erase j) (7*r) := by
  rintro x ⟨l,hl,hx⟩
  by_cases e : l = j
  · subst l
    exact ⟨i,Finset.mem_erase.mpr ⟨hne,hi⟩,by linarith [dist_triangle_right x (c i) (c j)]⟩
  · exact ⟨l,Finset.mem_erase.mpr ⟨e,hl⟩,by linarith⟩

theorem coalesce (c : ι → X) (hr : 0 < r) (p : ℕ) (hK : K.card ≤ p+1) :
    ∃ J ⊆ K, ∃ R : ℝ, 0 < R ∧ R ≤ 7^p*r ∧ Far c J R ∧ region c K r ⊆ region c J R := by
  classical
  induction p generalizing K r with
  | zero =>
    refine ⟨K,Finset.Subset.refl _,r,hr,by simp,?_,Set.Subset.rfl⟩
    intro i hi j hj hne
    exact (hne (Finset.card_le_one.mp hK i hi j hj)).elim
  | succ p ih =>
    by_cases f : Far c K r
    · refine ⟨K,Finset.Subset.refl _,r,hr,?_,f,Set.Subset.rfl⟩
      exact le_mul_of_one_le_left hr.le (one_le_pow₀ (by norm_num))
    · unfold Far at f
      push Not at f
      obtain ⟨i,hi,j,hj,hne,hc⟩ := f
      have hk : (K.erase j).card ≤ p+1 := by rw [Finset.card_erase_of_mem hj]; omega
      obtain ⟨J,hJ,R,hR,hR',far,cov⟩ := ih (by linarith : 0 < 7*r) hk
      exact ⟨J,Finset.Subset.trans hJ (Finset.erase_subset _ _),R,hR,
        by rwa [pow_succ,mul_assoc],far,Set.Subset.trans (merge hr hi hne hc) cov⟩

def radius (δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | p+1 => 4 * 7^p * (δ + radius δ p) + 2*δ

lemma radius_nonneg (hδ : 0 < δ) (p : ℕ) : 0 ≤ radius δ p := by
  induction p with
  | zero => exact le_rfl
  | succ p ih => rw [radius]; positivity

lemma radius_succ (hδ : 0 < δ) (p : ℕ) : radius δ p ≤ radius δ (p+1) := by
  have e := radius_nonneg hδ p
  have q : 1 ≤ (7:ℝ)^p := one_le_pow₀ (by norm_num)
  have c := mul_le_mul_of_nonneg_right q (by positivity : 0 ≤ δ+radius δ p)
  rw [radius]; linarith

lemma radius_mono (hδ : 0 < δ) : Monotone (radius δ) :=
  monotone_nat_of_le_succ (radius_succ hδ)

lemma radius_bounds (hδ : 0 < δ) {p : ℕ} (h : r ≤ 7^p * (δ+radius δ p)) (hr : 0 < r) :
    r ≤ radius δ (p+1) ∧ 2*r+δ ≤ radius δ (p+1) := by
  rw [radius]
  constructor <;> linarith

end
end HaefligerThurston.WeightedCE.Balls
