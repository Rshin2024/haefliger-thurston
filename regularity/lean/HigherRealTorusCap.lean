import HigherRealTorusAtlas

/-!
# Weighted vanishing on periodic jet bands

The support parameter has disappeared. One constant works for every
lower scale and every upper precision at each fixed arity. A finite
maximum then suffices for all arities needed in the templates.
-/

noncomputable section
namespace HaefligerThurston.TorusJets
open Smooth Prefix.Phase WeightedCE WeightedCE.Grading

variable {ι : Type} [Fintype ι] [DecidableEq ι] (b : Frame ι) (J : Type)

abbrev Band (a N : ℕ) := (weight b J).Slice a N (Int.natCast_nonneg a)

def identityMap : GradedMap (weight b J) (weight b J) where
  f := LinearMap.id
  degrees := fun _ _ h => h
  lie := fun _ _ _ _ => sub_self _

variable {a d N U : ℕ}

def project (h : d ≤ a) (k : U ≤ N) : Band b J a N →ₗ⁅ℚ⁆ Band b J d U :=
  (identityMap b J).projection (Int.ofNat_le.mpr h) (Int.ofNat_le.mpr k)

lemma project_apply (h : d ≤ a) (k : U ≤ N) (x : Band b J a N) :
    Slice.incl (project b J h k x) = (weight b J).mask U (Slice.incl x) := rfl

theorem nilpotent (h : 1 ≤ a) : LieRing.IsNilpotent (Band b J a N) :=
  Slice.nilpotent _ (by omega)

def Cap (K : ℕ) := ∀ (a d N U k : ℕ), 1 ≤ d → (K+1)*d ≤ a → U+K*d ≤ N →
  1 ≤ k → k ≤ Fintype.card ι → ∀ (h : d ≤ a) (e : U ≤ N),
    Kills (project b J h e) k

theorem cap : ∃ K : ℕ, 1 ≤ K ∧ Cap b J K := by
  obtain ⟨m,⟨C⟩⟩ := covering b (Fintype.card ι)
  obtain ⟨K,hK,h⟩ := (weighted J C).torus_cap
  refine ⟨K.toNat,by omega,?_⟩
  intro a d N U k hd ha hn hk hkn he hu
  apply ((identityMap b J).projection_iff (ha:=Int.natCast_nonneg a)
    (hb:=Int.natCast_nonneg d) (Int.ofNat_le.mpr he) (Int.ofNat_le.mpr hu) k).mpr
  have h₁ : K * (d:ℤ) ≤ a := by
    rw [← Int.toNat_of_nonneg (show 0 ≤ K by omega)]
    exact_mod_cast le_trans (Nat.mul_le_mul_right d (Nat.le_succ _)) ha
  have h₂ : (U:ℤ) + (K-1)*d ≤ N := by
    have hh : (U:ℤ) + K*d ≤ N := by
      rw [← Int.toNat_of_nonneg (show 0 ≤ K by omega)]
      exact_mod_cast hn
    rw [sub_mul,one_mul];omega
  intro z hz hc
  have ht : (identityMap b J).chain z = z := by
    change ExteriorAlgebra.map LinearMap.id z = z
    rw [ExteriorAlgebra.map_id];rfl
  rw [ht]
  exact h d (by omega) a N U h₁ h₂ k hk hkn _ hz hc

lemma Cap.mono {b : Frame ι} {J : Type} {K K' : ℕ} (h : Cap b J K)
    (le : K ≤ K') : Cap b J K' := by
  intro a d N U k hd ha hn
  exact h _ _ _ _ _ hd (le_trans (Nat.mul_le_mul_right d (Nat.succ_le_succ le)) ha)
    (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right d le) _) hn)

theorem all_used (q : ℕ) : ∃ K : ℕ, 1 ≤ K ∧
    ∀ j ≤ q, Cap b (Fin j × ι) K := by
  choose k hk h using fun i : Fin (q+1) => cap b (Fin i.val × ι)
  let K := Finset.univ.sup k
  have hK (i : Fin (q+1)) : k i ≤ K := Finset.le_sup (f:=k) (Finset.mem_univ i)
  refine ⟨K,(hk 0).trans (hK 0),?_⟩
  intro j hj
  exact (h ⟨j,by omega⟩).mono (hK _)

end HaefligerThurston.TorusJets
