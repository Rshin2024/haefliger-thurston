import HopfLeading
import HopfMaps
import HopfWords

/-!
# Direct integral comparison in degree one

A product with the BCH quadratic term has the expected commutator
subgroup. This argument needs neither dilation nor a comparison theorem.
-/

noncomputable section
namespace HaefligerThurston.Hopf
open WeightedCE ExteriorAlgebra
open scoped commutatorElement

namespace Direct
variable {L H : Type} [LieRing L] [LieAlgebra ℚ L] [Group H] {k : ℕ}

abbrev lcs (L : Type) [LieRing L] [LieAlgebra ℚ L] (k : ℕ) : Submodule ℚ L :=
  (LieModule.lowerCentralSeries ℚ L L k).toSubmodule

lemma stable (L : Type) [LieRing L] [LieAlgebra ℚ L] (k : ℕ) : Stable (lcs L k) :=
  fun _ _ hx => (LieModule.lowerCentralSeries ℚ L L k).lie_mem hx

lemma central (L : Type) [LieRing L] [LieAlgebra ℚ L] (k : ℕ) :
    CentralMod (lcs L k) (lcs L (k+1)) := by
  intro x y hy
  rw [lcs,LieModule.lowerCentralSeries_succ,LieSubmodule.mem_toSubmodule]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hy

variable (M : Model L H)

lemma move {I : Submodule ℚ L} (s : Stable I) (h : ∀ z ∈ I, M.exp z ∈ commutator H)
    {x y : L} (e : x-y ∈ I) (hx : M.exp x ∈ commutator H) : M.exp y ∈ commutator H := by
  obtain ⟨z,hz,he⟩ := M.difference s e
  have hv := h z hz
  rwa [he, Subgroup.mul_mem_cancel_left _ hx, Subgroup.inv_mem_iff] at hv

lemma descend (ht : Normalized M.terms)
    (h : ∀ z ∈ lcs L (k+2), M.exp z ∈ commutator H) :
    ∀ z ∈ lcs L (k+1), M.exp z ∈ commutator H := by
  intro z hz
  have e : lcs L (k+1) =
      Submodule.span ℚ {x | ∃ u : L, u ∈ (⊤ : LieIdeal ℚ L) ∧
        ∃ v ∈ LieModule.lowerCentralSeries ℚ L L k, ⁅u,v⁆ = x} := by
    rw [lcs, LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span']
  rw [e] at hz
  induction hz using Submodule.closure_induction with
  | zero => rw [M.exp_zero]; exact Subgroup.one_mem _
  | add x y _ hy ix iy =>
    rw [← e] at hy
    have hc := correction_mem (stable L (k+2)) (central L (k+1) x y hy) M.terms
    apply move M (stable L (k+2)) h (x:=law M.terms x y)
    · rw [law, add_sub_cancel_left]
      exact hc
    · rw [M.product]
      exact Subgroup.mul_mem _ ix iy
  | smul_mem q z hz =>
    obtain ⟨x,_,y,hy,rfl⟩ := hz
    rw [← smul_lie]
    apply move M (stable L (k+2)) h (commLog_leading (stable L (k+1))
      (central L (k+1)) (stable L (k+2)) ht (central L k _ _ hy))
    rw [M.comm_exp]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem exp_derived [LieRing.IsNilpotent L] (ht : Normalized M.terms) :
    ∀ z ∈ lcs L 1, M.exp z ∈ commutator H := by
  obtain ⟨n,hn⟩ := (LieModule.isNilpotent_iff ℚ L L).mp
    (inferInstance : LieRing.IsNilpotent L)
  have aux (b : ℕ) : ∀ j, n ≤ j+1+b → ∀ z ∈ lcs L (j+1), M.exp z ∈ commutator H := by
    induction b with
    | zero =>
      intro j hj z hz
      have h := LieModule.antitone_lowerCentralSeries ℚ L L (show n ≤ j+1 by omega) hz
      rw [hn, LieSubmodule.mem_bot] at h
      rw [h,M.exp_zero]
      exact Subgroup.one_mem _
    | succ b ih =>
      intro j hj
      exact descend M ht (ih (j+1) (by omega))
  exact aux n 0 (by omega)

lemma two_boundary {z : E L} (hz : z ∈ W ⊤ 2) :
    ∃ x ∈ lcs L 1, d z = ι ℚ x := by
  refine W_succ_induction hz ?_ ?_
  · intro x _ u hu
    rw [W_one] at hu
    obtain ⟨y,_,rfl⟩ := hu
    exact ⟨⁅x,y⁆,central L 0 _ _ (LieSubmodule.mem_top y),d_pair _ _⟩
  · rintro u v ⟨x,hx,ex⟩ ⟨y,hy,ey⟩
    exact ⟨x+y,Submodule.add_mem _ hx hy,by rw [map_add,ex,ey,map_add]⟩

lemma kills_one {P : Type} [LieRing P] [LieAlgebra ℚ P] {f : P →ₗ⁅ℚ⁆ L}
    (h : Kills f 1) (x : P) : f x ∈ lcs L 1 := by
  obtain ⟨z,hz,he⟩ := h _ (single_mem (Submodule.mem_top : x ∈ ⊤)) (d_single x)
  obtain ⟨y,hy,ey⟩ := two_boundary hz
  rw [ey, map_apply_ι, ι_inj] at he
  exact he ▸ hy

theorem integral_one [LieRing.IsNilpotent L] {P A : Type} [LieRing P] [LieAlgebra ℚ P] [Group A]
    {ts : Terms} (ht : Normalized ts) (X : Stage ts P A) (Y : Stage ts L H)
    {f : P →ₗ⁅ℚ⁆ L} (h : Kills f 1) : induced (X.map Y f) 1 = 0 := by
  rw [induced_one_zero_iff]
  intro a
  obtain ⟨x,rfl⟩ := X.exp.surjective a
  rw [← commutator_iff,Stage.map_exp]
  exact exp_derived Y.model ht _ (kills_one h x)

end Direct
end HaefligerThurston.Hopf
