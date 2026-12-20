import WeightedCEDiff

/-!
# Finite support enlargement and the corrected contraction

A ladder of j nested enlargements suffices to contract filtration j.
All identities hold simultaneously in the required degrees.  In particular
the homotopy used in the correction is one linear operator.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open ExteriorAlgebra

section Residual

variable {V : Type} [AddCommGroup V] [Module ℚ V]

def residual (δ h : V →ₗ[ℚ] V) := LinearMap.id - δ ∘ₗ h - h ∘ₗ δ

lemma residual_apply (δ h : V →ₗ[ℚ] V) (x : V) :
    residual δ h x = x - δ (h x) - h (δ x) := rfl

lemma residual_comm (δ h : V →ₗ[ℚ] V) (hs : ∀ x, δ (δ x) = 0) (x : V) :
    residual δ h (δ x) = δ (residual δ h x) := by
  rw [residual_apply,residual_apply,hs,map_zero,sub_zero,map_sub,map_sub,hs,sub_zero]

lemma residual_comp (δ h g : V →ₗ[ℚ] V) (hs : ∀ x, δ (δ x) = 0) (x : V) :
    residual δ (h + g ∘ₗ residual δ h) x = residual δ g (residual δ h x) := by
  rw [residual_apply,residual_apply δ g,LinearMap.add_apply,LinearMap.add_apply,
    LinearMap.comp_apply,LinearMap.comp_apply,residual_comm δ h hs,map_add]
  simp only [residual_apply]
  abel

lemma residual_zero_iff (δ h : V →ₗ[ℚ] V) (x : V) :
    residual δ h x = 0 ↔ δ (h x) + h (δ x) = x := by
  rw [residual_apply,sub_eq_zero,sub_eq_iff_eq_add',eq_comm]

end Residual

variable {L : Type} [LieRing L] [LieAlgebra ℚ L]
variable {I A J O : Submodule ℚ L} {n k j p q : ℕ} {u v z : E L}

namespace LocalStep

variable (S : LocalStep I A J O n)

def h := splitH S.θ S.H

lemma map_filt (hk : k ≤ n+1) (hz : z ∈ filt I O k j) :
    S.h z ∈ filt J O (k+1) j := by
  refine filt_map S.h hz ?_
  intro p q hp hk' hj a ha b hb
  rw [← hk']
  exact filt_mono (by omega) (S.split_mem hp (by omega) ha hb)

lemma hd_error (di : Distant I O) (si : Stable I) (so : Stable O)
    (hp : 1 ≤ p) (hn : p+q ≤ n) (hu : u ∈ W I p) (hv : v ∈ marked O q) :
    S.h (d (u*v)) - S.H (d u) * v ∈ filt J O (p+q+1) q := by
  have a := S.map_filt (by omega : p+q ≤ n+1) (cross_filt di si so hp hu hv)
  rw [cross,map_sub] at a
  have b : S.h (d u*v) - S.H (d u) * v ∈ filt J O (p+q+1) q := by
    cases p with
    | zero => omega
    | succ p =>
      by_cases e : p = 0
      · subst p; rw [d_one_mem hu,zero_mul,map_zero,map_zero,zero_mul,sub_zero]
        exact Submodule.zero_mem _
      · rw [show p.succ+q+1 = p+q+2 by omega]
        exact S.split_error (by omega) (by omega) (d_mem si hu) hv
  simpa only [h,sub_add_sub_cancel] using Submodule.add_mem _ a b

lemma dh_error (dj : Distant J O) (sj : Stable J) (so : Stable O)
    (hp : 1 ≤ p) (hn : p+q ≤ n) (hu : u ∈ W I p) (hv : v ∈ marked O q) :
    d (S.h (u*v)) - d (S.H u) * v ∈ filt J O (p+q+1) q := by
  have a := d_filt dj sj so (S.split_error hp hn hu hv)
  rw [map_sub] at a
  have b := cross_filt dj sj so (by omega : 1 ≤ p+1)
    (S.degree _ hp (by omega) _ (W_mono S.incl hu)) hv
  rw [cross,show p+1+q = p+q+1 by omega] at b
  simpa only [h,sub_add_sub_cancel] using Submodule.add_mem _ a b

theorem lower (di : Distant I O) (dj : Distant J O)
    (si : Stable I) (sj : Stable J) (so : Stable O)
    (hk : k ≤ n+1) (hz : z ∈ filt I O k (j+1)) :
    residual d S.h z ∈ filt J O k j := by
  refine filt_map (residual d S.h) hz ?_
  intro p q hp hk' hj a ha b hb
  have c := Submodule.add_mem _
    (S.dh_error dj sj so hp (by omega) ha hb)
    (S.hd_error di si so hp (by omega) ha hb)
  rw [sub_add_sub_comm,← add_mul,S.contract p hp (by omega) _ (W_mono S.incl ha)] at c
  rw [← hk',residual_apply,sub_sub]
  exact filt_mono (by omega : q ≤ j) (by simpa only [neg_sub] using Submodule.neg_mem _ c)

end LocalStep

/-- Every step has an intermediate support A for the split, and a larger
support J for the inductive homotopy. -/
inductive Ladder (O : Submodule ℚ L) (n : ℕ) : Submodule ℚ L → ℕ → Prop
  | nil (I : Submodule ℚ L) : Ladder O n I 0
  | cons {I A J : Submodule ℚ L} {j : ℕ} (S : LocalStep I A J O n)
      (di : Distant I O) (dj : Distant J O) (si : Stable I) (sj : Stable J)
      (rest : Ladder O n J j) : Ladder O n I (j+1)

theorem Ladder.contract (so : Stable O) (steps : Ladder O n I j) :
    ∃ H : E L →ₗ[ℚ] E L, ∀ k ≤ n+1, ∀ z ∈ filt I O k j,
      d (H z) + H (d z) = z ∧ H z ∈ W ⊤ (k+1) := by
  induction steps with
  | nil I =>
    refine ⟨0,?_⟩
    intro k _ z hz
    rw [filt_zero,Submodule.mem_bot] at hz
    subst z; simp
  | cons S di dj si sj rest ih =>
    obtain ⟨g,hg⟩ := ih
    refine ⟨S.h + g ∘ₗ residual d S.h,?_⟩
    intro k hk z hz
    obtain ⟨he,hm⟩ := hg _ hk _ (S.lower di dj si sj so hk hz)
    constructor
    · rw [← residual_zero_iff,residual_comp d S.h g d_sq,residual_zero_iff]
      exact he
    · exact Submodule.add_mem _ (filt_degree (S.map_filt hk hz)) hm

/-- Dense support parameters supply any finite ladder. -/
theorem ladder_of_dense {T : Type} [LinearOrder T] [DenselyOrdered T]
    (F : T → Submodule ℚ L) (stop : T) (s : T) (hs : s < stop)
    (dist : ∀ r < stop, Distant (F r) O) (stab : ∀ r < stop, Stable (F r))
    (step : ∀ r a b, r < a → a < b → b < stop → Nonempty (LocalStep (F r) (F a) (F b) O n))
    (j : ℕ) : Ladder O n (F s) j := by
  induction j generalizing s with
  | zero => exact .nil _
  | succ j ih =>
    obtain ⟨a,ha,ha'⟩ := exists_between hs
    obtain ⟨b,hb,hb'⟩ := exists_between ha'
    obtain ⟨S⟩ := step _ _ _ ha hb hb'
    exact .cons S (dist s hs) (dist b hb') (stab s hs) (stab b hb') (ih b hb')

end
end HaefligerThurston.WeightedCE
