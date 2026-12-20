import Pair.MGroup
import Pair.MGroupDiff
import Pair.MGroupLower
import Pair.MGroupCard

/-! # Continuum rank in every detected degree of discrete group homology -/
noncomputable section
namespace HTPair.M
open Cardinal Equiv Critical.Component

variable {d : Shape}

/-- A single family of commuting tuples, with uniformly small displacements. -/
theorem subgroup_tori (h : IndependentFamily d) (S : Subgroup (D d))
    (h₀ : component (E d) (d.d+1) ≤ S) (hs : S ≤ compactGroup d)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ F : Branch → Fin d.p → S,
      (∀ b i, Critical.Small (d.d+1) 1 δ (F b i).val) ∧
      (∀ b i j, i ≠ j → ∀ x, (F b i).val x = x ∨ (F b j).val x = x) ∧
      (∀ b i j, F b i * F b j = F b j * F b i) ∧ Nonbounds F := by
  let ε := min δ (1/2)
  have he : 0 < ε := lt_min hδ (by norm_num)
  have he' : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨f,hf,hsep,hi⟩ := h ε he
  let F : Branch → Fin d.p → S :=
    fun b i => ⟨f b i, h₀ (small_mem (Nat.succ_pos d.d) (hf b i) he')⟩
  refine ⟨F,fun b i => (hf b i).mono le_rfl (min_le_left _ _),hsep,?_,to_nonbounds hs F hi⟩
  intro b i j
  by_cases h : i = j
  · rw [h]
  exact Subtype.ext (commuting (hsep b i j h))

open groupHomology in
private theorem torus_cycle {G : Type} [Group G] {p : ℕ} (f : Fin (p+1) → G)
    (h : ∀ i j, f i * f j = f j * f i) :
    (inhomogeneousChains.d (Rep.trivial ℤ G ℤ) p).hom (torus f) = 0 := by
  rw [torus,map_sum]
  refine Eq.trans ?_ (HTPair.G.bd_torus f h)
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul]
  exact congrArg (fun z => (Perm.sign σ : ℤ) • z)
    ((differential_single p (f ∘ σ) 1).trans (one_smul ℤ _))

private theorem torus_ranks {S : Subgroup (D d)} (hs : S ≤ compactGroup d)
    {p : ℕ} (hp : 0 < p) (F : Branch → Fin p → S)
    (hc : ∀ b i j, F b i * F b j = F b j * F b i) (hi : Nonbounds F) :
    Module.rank ℤ ↥(groupHomology (Rep.trivial ℤ ↥S ℤ) p) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥(groupHomology (Rep.trivial ℚ ↥S ℚ) p) = 2 ^ ℵ₀ := by
  cases p with
  | zero => exact (Nat.lt_irrefl _ hp).elim
  | succ p =>
    obtain ⟨hz,hq⟩ := group_lower (G:=↥S) (p:=p) (fun b => torus (F b))
      (fun b => torus_cycle (F b) (hc b)) (fun l t ht z i hzi w => by
        rw [differential_sum]
        exact hi l t ht z i hzi w)
    have h : ∀ f : S, Continuous (f.val : E d → E d) := fun f => (hs f.property).1.continuous
    exact ⟨HTFamily.M.rank_continuum (group_card h ℤ p) hz,
      HTFamily.M.rank_continuum (group_card h ℚ p) hq⟩

theorem ranks_of_family (h : IndependentFamily d) (S : Subgroup (D d))
    (h₀ : component (E d) (d.d+1) ≤ S) (hs : S ≤ compactGroup d) :
    Module.rank ℤ ↥(groupHomology (Rep.trivial ℤ ↥S ℤ) d.p) = 2 ^ ℵ₀ ∧
    Module.rank ℚ ↥(groupHomology (Rep.trivial ℚ ↥S ℚ) d.p) = 2 ^ ℵ₀ := by
  obtain ⟨F,_,_,hc,hi⟩ := subgroup_tori h S h₀ hs 1 zero_lt_one
  exact torus_ranks hs (by have := d.hp; omega) F hc hi

#print axioms ranks_of_family

end HTPair.M
