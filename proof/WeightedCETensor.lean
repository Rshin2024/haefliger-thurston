import WeightedCERows
import Mathlib.LinearAlgebra.TensorAlgebra.Basic

/-!
# Right folds on the ordinary tensor algebra

The state contains the unprocessed tensor as well as the running output.
This gives a linear recursion scheme for the antisymmetric insertion
operator and the diagonal infinitesimal action.
-/

namespace HaefligerThurston.WeightedCE.Tensor
noncomputable section

abbrev T (L : Type) [AddCommGroup L] [Module ℚ L] := TensorAlgebra ℚ L

variable {L : Type} [AddCommGroup L] [Module ℚ L]
variable {N : Type} [AddCommGroup N] [Module ℚ N]

abbrev letter : L →ₗ[ℚ] T L := TensorAlgebra.ι ℚ

@[elab_as_elim] lemma induction {C : T L → Prop}
    (scalar : ∀ r : ℚ, C (algebraMap ℚ _ r))
    (add : ∀ x y, C x → C y → C (x+y))
    (cons : ∀ x y, C y → C (letter x * y)) (x : T L) : C x := by
  have a (t : T L) : ∀ y, (∀ r : ℚ, C (y * algebraMap ℚ _ r)) →
      ∀ r : ℚ, C ((t*y) * algebraMap ℚ _ r) := by
    induction t using TensorAlgebra.induction with
    | algebraMap s =>
      intro y hy r
      rw [Algebra.commutes,mul_assoc,← map_mul]
      exact hy _
    | ι i =>
      intro y hy r; rw [mul_assoc]; exact cons _ _ (hy r)
    | mul x y hx hy =>
      intro z hz r; rw [mul_assoc x]; exact hx _ (hy z hz) r
    | add x y hx hy =>
      intro z hz r; rw [add_mul,add_mul]; exact add _ _ (hx _ hz r) (hy _ hz r)
  simpa using a x 1 (fun r => by rw [one_mul]; exact scalar r) 1

def foldState (f : L →ₗ[ℚ] T L × N →ₗ[ℚ] N) :
    L →ₗ[ℚ] Module.End ℚ (T L × N) :=
  LinearMap.mk₂ ℚ (fun x v => (letter x * v.1, f x v))
    (by intros; simp [add_mul]) (by intros; simp)
    (by intros; simp [mul_add]) (by intros; simp)

def foldAux (f : L →ₗ[ℚ] T L × N →ₗ[ℚ] N) (u : N) : T L →ₗ[ℚ] T L × N :=
  (TensorAlgebra.lift ℚ (foldState f)).toLinearMap.flip (1,u)

def fold (f : L →ₗ[ℚ] T L × N →ₗ[ℚ] N) (u : N) : T L →ₗ[ℚ] N :=
  LinearMap.snd ℚ _ _ ∘ₗ foldAux f u

variable (f : L →ₗ[ℚ] T L × N →ₗ[ℚ] N) (u : N)

lemma foldAux_cons (x : L) (z : T L) : foldAux f u (letter x * z) =
    (letter x * (foldAux f u z).1, f x (foldAux f u z)) := by
  change TensorAlgebra.lift ℚ (foldState f) (TensorAlgebra.ι ℚ x * z) (1,u) = _
  rw [map_mul,TensorAlgebra.lift_ι_apply]
  rfl

lemma foldAux_scalar (r : ℚ) : foldAux f u (algebraMap ℚ (T L) r) = r • (1,u) := by
  change TensorAlgebra.lift ℚ (foldState f) (algebraMap ℚ _ r) (1,u) = _
  rw [AlgHom.commutes]
  rfl

lemma foldAux_fst (z : T L) : (foldAux f u z).1 = z := by
  induction z using Tensor.induction with
  | scalar r => rw [foldAux_scalar,Prod.smul_fst,Algebra.algebraMap_eq_smul_one]
  | add x y hx hy => rw [map_add,Prod.fst_add,hx,hy]
  | cons x z ih => rw [foldAux_cons]; exact congrArg (letter x * ·) ih

lemma fold_scalar (r : ℚ) : fold f u (algebraMap ℚ _ r) = r • u := by
  change (foldAux f u _).2 = _
  rw [foldAux_scalar,Prod.smul_snd]

lemma fold_one : fold f u 1 = u := by simpa using fold_scalar f u 1

lemma fold_cons (x : L) (z : T L) : fold f u (letter x * z) = f x (z,fold f u z) := by
  change (foldAux f u _).2 = _
  rw [foldAux_cons]
  change f x (foldAux f u z) = _
  exact congrArg (f x) (Prod.ext (foldAux_fst f u z) rfl)

variable {I : Submodule ℚ L} {p : ℕ} {z : T L}

def power (I : Submodule ℚ L) (p : ℕ) := (I.map letter) ^ p

lemma tensor_cons {x : L} (hx : x ∈ I) (hz : z ∈ power I p) :
    letter x * z ∈ power I (p+1) := by
  rw [power,pow_succ']
  exact Submodule.mul_mem_mul (Submodule.mem_map.mpr ⟨x,hx,rfl⟩) hz

@[elab_as_elim] lemma power_induction {P : ∀ n z, z ∈ power I n → Prop}
    (scalar : ∀ r : ℚ, P 0 (algebraMap ℚ _ r) (by rw [power,pow_zero]; exact Submodule.algebraMap_mem _))
    (add : ∀ n u v (hu : u ∈ power I n) (hv : v ∈ power I n),
      P n u hu → P n v hv → P n (u+v) (Submodule.add_mem _ hu hv))
    (cons : ∀ n x u (hx : x ∈ I) (hu : u ∈ power I n),
      P n u hu → P (n+1) (letter x * u) (tensor_cons hx hu))
    (hz : z ∈ power I p) : P p z hz := by
  refine Submodule.pow_induction_on_left' _ (C := P) scalar ?_ ?_ hz
  · intro u v n hu hv iu iv; exact add n u v hu hv iu iv
  · intro a ha n u hu iu
    obtain ⟨x,hx,rfl⟩ := ha
    exact cons n x u hx hu iu

end
end HaefligerThurston.WeightedCE.Tensor
