import RankAdapted

/-! Larger minors act nilpotently modulo boundaries. Once the lower
pivot coordinates are set to zero, their determinants give the same
conclusion for each of the individual remaining lower entries. -/
noncomputable section
namespace HaefligerThurston.Rank
open Module Matrix
variable {M A : Type} [AddCommGroup M] [Module ℝ M] [CommRing A]

lemma power_congr {X Y : End ℝ M} {B : Submodule ℝ M}
    (s : Stable X B) (h : ∀ v, Y v - X v ∈ B) (n : ℕ) (x : M) :
    (Y^n) x - (X^n) x ∈ B := by
  induction n with
  | zero => rw [pow_zero,pow_zero,sub_self];exact B.zero_mem
  | succ n ih =>
    have hs := s ih
    rw [map_sub] at hs
    rw [pow_succ',pow_succ',End.mul_apply,End.mul_apply]
    exact (sub_add_sub_cancel (Y ((Y^n) x)) _ (X ((X^n) x))) ▸
      B.add_mem (h ((Y^n) x)) hs

namespace Weyl
variable {R J : Type} [DecidableEq R] [DecidableEq J] [Fintype J] [Fintype R] {r : ℕ}
   (W : Weyl R J A M) (p : Pivot R J r)

lemma preserve_coord (a : A) : Stable (W.φ a) (W.eliminate p) :=
  stable_cut (W.coord_bnd a) Finset.univ (X:=W.coords p)
      (fun _ _ => as_functions (coefficient_commute ..))

lemma preserve_saturated (a : A) : Stable (W.φ a) (W.K p) :=
  sat_stable _ (W.preserve_coord p a) (as_functions (coefficient_commute ..))

lemma bnd_included : W.B ≤ W.K p :=
  le_trans le_sup_left (le_sat (W.t_preserves p))

lemma coord_included : discarded (W.C p) ≤ W.K p :=
  le_trans le_sup_right (le_sat (W.t_preserves p))

lemma minor_difference (i : Other p.row) (b : Other p.col) (v : M) :
    (W.t (p.ext i b)) v - (W.t p * W.Y p i b) v ∈ W.eliminate p := by
  obtain ⟨c,hc⟩ := p.along_first_row W.y i b
  change W.φ _ v - (W.φ _ * W.φ _) v ∈ _
  rw [hc,map_add,map_mul,map_sum,LinearMap.add_apply, add_sub_cancel_left,LinearMap.sum_apply]
  apply Submodule.sum_mem
  intro j _
  rw [map_mul,End.mul_apply]
  exact Submodule.mem_sup_right (coord_discarded (W.C p) i j _)

lemma minor_nil (h : ∀ q : Pivot R J (r+1), ∀ v ∈ W.Z, ∃ n : ℕ, (W.t q)^[n] v ∈ W.B)
    (i : Other p.row) (b : Other p.col) (v : M) (hv : v ∈ W.Z) :
    ∃ n : ℕ, (W.Y p i b)^[n] v ∈ W.K p := by
  obtain ⟨n,hn⟩ := h (p.ext i b) v hv
  rw [← End.coe_pow] at hn
  have hxy : Stable (W.t p * W.Y p i b) (W.eliminate p) :=
    fun _ e => W.t_preserves p (W.preserve_coord p _ e)
  have e := power_congr hxy (W.minor_difference p i b) n v
  have hm := ((W.eliminate p).sub_mem_iff_right (Submodule.mem_sup_left hn)).mp e
  have com : Commute (W.t p) (W.Y p i b) := coefficient_commute .. 
  rw [com.mul_pow,End.mul_apply, End.coe_pow,End.coe_pow] at hm
  exact ⟨n,n,hm⟩

end Weyl
end HaefligerThurston.Rank
