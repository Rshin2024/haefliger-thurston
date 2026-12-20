import WeightedCEBalanced
import WeightedCEProject

/-!
# From exact free rows to the horizontal homotopy

The row realization records the two chain maps between the balanced
tensor product and the exterior row, and that the section is split.
The maps need only have these properties on the indicated subspaces.
No contractibility, exactness, or flatness of the specialized row is
assumed. The projections constructing the global map are computed by
the exterior counter.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {P B : Submodule ℚ L}
variable {R A T ι : Type} [Ring R] [AddCommGroup A] [Module R A] [Module ℚ A]
  [AddCommGroup T] [Module Rᵐᵒᵖ T] [Module ℚ T]

structure Realization (S : Semidirect P B) (C : Row R A ι) (T : Type)
    [AddCommGroup T] [Module Rᵐᵒᵖ T] [Module ℚ T] (p : ℕ) where
  lift : E L →ₗ[ℚ] Bal R A T
  lower : Bal R A T →ₗ[ℚ] E L
  lift_mem : ∀ i, ∀ x ∈ bi P B i p, lift x ∈ C.layer T i
  lower_mem : ∀ i, ∀ x ∈ C.layer T i, lower x ∈ bi P B i p
  lift_chain : ∀ i, ∀ x ∈ bi P B i p, lift (S.hor x) = Bal.extend T C.D (lift x)
  lower_chain : ∀ i, ∀ x ∈ C.layer T i, S.hor (lower x) = lower (Bal.extend T C.D x)
  retract : ∀ i, ∀ x ∈ bi P B i p, lower (lift x) = x

/-- Rows can have different rings and modules for different p. -/
inductive Realized (S : Semidirect P B) (p n : ℕ) : Prop
  | mk {R A T ι : Type} [Ring R] [AddCommGroup A] [Module R A] [Module ℚ A]
      [AddCommGroup T] [Module Rᵐᵒᵖ T] [Module ℚ T]
      (C : Row R A ι) (model : Realization S C T p) (exactness : C.Exact (n+1-p))

variable {S : Semidirect P B} {p i n : ℕ} {z : E L}

def HorizontalAt (S : Semidirect P B) (p n : ℕ) (h : E L →ₗ[ℚ] E L) : Prop :=
  ∀ i : ℕ, i+p ≤ n → ∀ z ∈ bi P B i p,
    h z ∈ bi P B (i+1) p ∧ S.hor (h z) + h (S.hor z) = z

lemma Realized.homotopy (M : Realized S p n) :
    ∃ h, HorizontalAt S p n h := by
  cases M with
  | @mk R A T ι _ _ _ _ _ _ _ C model ex =>
    obtain ⟨h,hr,hc⟩ := C.free_lift _ ex
    refine ⟨model.lower ∘ₗ Bal.extend T h ∘ₗ model.lift,?_⟩
    intro i hi z hz
    have m := model.lift_mem i z hz
    have m' := C.extend_raises hr m
    refine ⟨model.lower_mem _ _ m',?_⟩
    simp only [LinearMap.comp_apply,model.lower_chain _ _ m',model.lift_chain _ _ hz,
      ← map_add,C.extend_contracts hc (by omega : i < n+1-p) m,model.retract _ _ hz]

/-- A simultaneous degree range, including every positive supported degree. -/
def Horizontal (S : Semidirect P B) (n : ℕ) (h : E L →ₗ[ℚ] E L) : Prop :=
  ∀ p, HorizontalAt S (p+1) n h

namespace Semidirect

variable (S)

def assemble (n : ℕ) (g : ℕ → E L →ₗ[ℚ] E L) : E L →ₗ[ℚ] E L :=
  ∑ q ∈ Finset.range n, g q ∘ₗ S.extract (q+1)

lemma assemble_bi (g : ℕ → E L →ₗ[ℚ] E L) (hp : p < n) (hz : z ∈ bi P B i (p+1)) :
    S.assemble n g z = g p z := by
  rw [assemble,LinearMap.sum_apply,Finset.sum_eq_single p]
  · simp [S.extract_bi hz]
  · intro q _ hq
    simp [S.extract_bi hz,hq]
  · intro h; exact (h (Finset.mem_range.mpr hp)).elim

theorem horizontal_of_rows (rows : ∀ p < n, Realized S (p+1) n) :
    ∃ h, Horizontal S n h := by
  have each (p : ℕ) : ∃ h, HorizontalAt S (p+1) n h := by
    by_cases e : p < n
    · exact (rows p e).homotopy
    · refine ⟨0,?_⟩
      intro i hi
      omega
  choose g hg using each
  refine ⟨S.assemble n g,?_⟩
  intro p i hi z hz
  obtain ⟨hm,he⟩ := hg p i hi z hz
  rw [S.assemble_bi g (by omega : p < n) hz]
  refine ⟨hm,?_⟩
  cases i with
  | zero =>
    rw [bi_zero] at hz
    rw [S.hor_B hz,map_zero] at he ⊢
    exact he
  | succ i =>
    rw [S.assemble_bi g (by omega : p < n) (S.hor_mem hz)]
    exact he

end Semidirect
end
end HaefligerThurston.WeightedCE
