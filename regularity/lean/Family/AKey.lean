import Family.ASignal
import Family.CGroup

/-! Pulling scalar functions back along the inverse actor permutes the probe family. -/
noncomputable section
namespace HTFamily.A
variable {d : ℕ} [NeZero d] {b : Maps d}

def principal (d : ℕ) [NeZero d] : Key d := ⟨1, 1, uniformD_one, lip.one⟩

def move (hb : uniformD b) (k : Key d) : Key d :=
  ⟨k.a * b⁻¹, shift b k.w, k.actor.mul hb.inv, k.weight.comp hb.inv⟩

lemma move_surj (hb : uniformD b) : Function.Surjective (move hb) := by
  intro k
  refine ⟨move hb.inv k, ?_⟩
  have shift_cancel : shift b (shift b⁻¹ k.w) = k.w := by
    funext n x
    change k.w n (((b n)⁻¹)⁻¹ ((b n)⁻¹ x)) = k.w n x
    rw [inv_inv]
    exact congrArg (k.w n) ((b n).apply_symm_apply x)
  unfold move
  simp only [inv_inv, mul_inv_cancel_right, shift_cancel]

lemma read_principal (T : Fin 2 → Maps d → Probe d) (i : Fin 2) :
    read T i (principal d) = T i 1 := by
  funext n x
  change (1 : ℝ) • T i 1 n x = T i 1 n x
  rw [one_smul]

end HTFamily.A
