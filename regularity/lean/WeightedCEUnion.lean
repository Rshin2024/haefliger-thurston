import WeightedCEDisjoint

/-!
# Contracting disjoint unions by the first positive factor

On chains having a positive inner prefix, apply the inner contraction
to the prefix. On outer-only chains use the outer contraction. The
operators agree with this prescription regardless of their value in
degree zero.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open ExteriorAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℚ L]
variable {I O J B : Submodule ℚ L} {u v z : E L} {p q k n : ℕ}
variable {θ : L →ₗ[ℚ] L} {H G : E L →ₗ[ℚ] E L}

def combine (θ : L →ₗ[ℚ] L) (H G : E L →ₗ[ℚ] E L) :=
  splitH θ H + (G - splitH θ H) ∘ₗ outerMap θ

lemma combine_outer (hO : ∀ x ∈ O, θ x = 0) (hv : v ∈ W O q) :
    combine θ H G v = G v := by
  rw [combine,LinearMap.add_apply,LinearMap.comp_apply,outerMap_fixed θ hO hv,
      LinearMap.sub_apply,add_sub_cancel]

lemma combine_inner (hI : ∀ x ∈ I, θ x = x) (hO : ∀ x ∈ O, θ x = 0)
    (hp : 1 ≤ p) (hu : u ∈ W I p) (hv : v ∈ W O q) :
    combine θ H G (u*v) = H u * v := by
  rw [combine,LinearMap.add_apply,LinearMap.comp_apply,outerMap_zero θ hI hp hu,map_zero,
    add_zero,split_far θ H hI hO hu hv]

lemma combine_d (hI : ∀ x ∈ I, θ x = x) (hO : ∀ x ∈ O, θ x = 0)
    (si : Stable I) (so : Stable O) (far : Distant I O)
    (hp : 1 ≤ p) (hu : u ∈ W I p) (hv : v ∈ W O q) :
    combine θ H G (d (u*v)) = H (d u) * v + H (σ u) * d v := by
  rw [d_far far hu hv,map_add]
  congr 1
  · cases p with
    | zero => omega
    | succ p =>
      by_cases e : p=0
      · subst p; rw [d_one_mem hu,zero_mul,map_zero,map_zero,zero_mul]
      · exact combine_inner hI hO (by omega) (d_mem si hu) hv
  · cases q with
    | zero => rw [d_zero_mem hv,mul_zero,map_zero,mul_zero]
    | succ q => exact combine_inner hI hO hp (σ_mem hu) (d_mem so hv)

lemma combine_mul (hI : ∀ x ∈ I, θ x = x) (hO : ∀ x ∈ O, θ x = 0)
    (si : Stable I) (so : Stable O) (far : Distant J O) (ii : I ≤ J) (oo : O ≤ B)
    (ch : ContractsOn I J n H) (cg : ContractsOn O B n G)
    (hk : 1 ≤ p+q) (hn : p+q ≤ n) (hu : u ∈ W I p) (hv : v ∈ W O q) :
    d (combine θ H G (u*v)) + combine θ H G (d (u*v)) = u*v ∧
    combine θ H G (u*v) ∈ W (J ⊔ B) (p+q+1) := by
  by_cases hp : p = 0
  · subst p
    rw [Nat.zero_add] at hk hn ⊢
    have h : u*v ∈ W O q := by
      rw [W_zero] at hu
      obtain ⟨r,rfl⟩ := Submodule.mem_one.mp hu
      rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ hv
    have hd : combine θ H G (d (u*v)) = G (d (u*v)) := by
      cases q with
      | zero => omega
      | succ q => exact combine_outer hO (d_mem so h)
    rw [combine_outer hO h,hd]
    obtain ⟨e,m⟩ := cg _ hk hn _ h
    exact ⟨e,W_mono le_sup_right m⟩
  · have hpos : 1 ≤ p := by omega
    have d0 : Distant I O := fun x hx y hy => far x (ii hx) y hy
    obtain ⟨e,m⟩ := ch p hpos (by omega) u hu
    rw [combine_inner hI hO hpos hu hv]
    constructor
    · rw [d_far far m hv,combine_d hI hO si so d0 hpos hu hv,σ_odd hu m,
         neg_mul,add_add_add_comm,add_neg_cancel,add_zero,← add_mul,e]
    · rw [show p+q+1=p+1+q by omega]
      exact join_mem (W_mono le_sup_left m) (W_mono (oo.trans le_sup_right) hv)

theorem combine_contracts (hI : ∀ x ∈ I, θ x = x) (hO : ∀ x ∈ O, θ x = 0)
    (si : Stable I) (so : Stable O) (far : Distant J O) (ii : I ≤ J) (oo : O ≤ B)
    (ch : ContractsOn I J n H) (cg : ContractsOn O B n G) :
    ContractsOn (I ⊔ O) (J ⊔ B) n (combine θ H G) := by
  intro k hk hn z hz
  constructor
  · rw [← residual_zero_iff,← Submodule.mem_bot (R := ℚ)]
    refine blocks_map (residual d (combine θ H G)) hz ?_
    rintro p q rfl u hu v hv
    rw [Submodule.mem_bot,residual_zero_iff]
    exact (combine_mul hI hO si so far ii oo ch cg hk hn hu hv).1
  · refine blocks_map (combine θ H G) hz ?_
    rintro p q rfl u hu v hv
    exact (combine_mul hI hO si so far ii oo ch cg hk hn hu hv).2

lemma restrict_contracts {I' J' : Submodule ℚ L} (hi : I' ≤ I) (hj : J ≤ J')
    (h : ContractsOn I J n H) : ContractsOn I' J' n H := by
  intro p hp hn z hz
  obtain ⟨e,m⟩ := h p hp hn z (W_mono hi hz)
  exact ⟨e,W_mono hj m⟩

lemma trivial_contracts (J : Submodule ℚ L) (n : ℕ) : ContractsOn ⊥ J n 0 := by
  intro k hk _ z hz
  cases k with
  | zero => omega
  | succ k =>
    rw [W_succ,Submodule.map_bot,Submodule.bot_mul,Submodule.mem_bot] at hz
    subst z
    simp

end
end HaefligerThurston.WeightedCE
