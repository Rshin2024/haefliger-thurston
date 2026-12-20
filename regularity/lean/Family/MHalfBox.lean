import FiniteCritical.HurBox
import Family.MHalfDefs
import Mathlib.Tactic.Ring

/-!
# The two simplex halves in cube coordinates

The final stick allocates the mass left by all preceding coordinates
between the last two vertices. Its two half intervals therefore give
the affine halves, including on faces where the mass is zero.
-/

noncomputable section
namespace HTFamily.M
open FiniteOrderTools.Hur
open scoped unitInterval

def half₀ (t : unitInterval) : unitInterval :=
  ⟨t.val / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩

def half₁ (t : unitInterval) : unitInterval :=
  ⟨(t.val + 1) / 2, by constructor <;> linarith [t.property.1, t.property.2]⟩

@[simp] lemma half₀_val (t : unitInterval) : (half₀ t).val = t.val / 2 := rfl
@[simp] lemma half₁_val (t : unitInterval) : (half₁ t).val = (t.val + 1) / 2 := rfl

variable {k : ℕ}

private def prefixBox (u : B (k+1)) : S k := box k (fun i => u i.castSucc)

private lemma first_weight (u : B (k+1)) :
    (box (k+1) u).val 0 = 1 - (u 0).val :=
  Sticks.first (u 0) (box k (fun i => u i.succ))

private lemma later_weight (u : B (k+1)) (j : Fin (k+1)) :
    (box (k+1) u).val j.succ = (u 0).val * (box k (fun i => u i.succ)).val j :=
  Sticks.later (u 0) (box k (fun i => u i.succ)) j

private lemma final_stick (u : B (k+1)) :
    (∀ i : Fin k, (box (k+1) u).val i.castSucc.castSucc =
      (prefixBox u).val i.castSucc) ∧
    (box (k+1) u).val (Fin.last k).castSucc =
      (prefixBox u).val (Fin.last k) * (1 - (u (Fin.last k)).val) ∧
    (box (k+1) u).val (Fin.last (k+1)) =
      (prefixBox u).val (Fin.last k) * (u (Fin.last k)).val := by
  induction k with
  | zero =>
    have h (v : S 0) : v.val 0 = 1 := by
      rw [Sticks.single v]
      simp
    refine ⟨fun i => Fin.elim0 i, ?_, ?_⟩
    · change (box 1 u).val 0 = (prefixBox u).val 0 * (1 - (u 0).val)
      rw [first_weight, h, one_mul]
    · change (box 1 u).val (Fin.succ (0 : Fin 1)) = (prefixBox u).val 0 * (u 0).val
      rw [later_weight, h, h, mul_one, one_mul]
  | succ k ih =>
    let v : B (k+1) := fun i => u i.succ
    let w : B (k+1) := fun i => u i.castSucc
    obtain ⟨he,hp,hq⟩ := ih v
    have step (j : Fin (k+1)) :
        (prefixBox u).val j.succ = (u 0).val * (prefixBox v).val j :=
      later_weight w j
    refine ⟨?_, ?_, ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => exact (first_weight u).trans (first_weight w).symm
      | succ i =>
        exact (later_weight u i.castSucc.castSucc).trans
          ((congrArg (fun a => (u 0).val * a) (he i)).trans (step i.castSucc).symm)
    · exact (later_weight u (Fin.last k).castSucc).trans
        ((congrArg (fun a => (u 0).val * a) hp).trans
          ((mul_assoc _ _ _).symm.trans
            (congrArg (fun a => a * (1 - (v (Fin.last k)).val)) (step (Fin.last k)).symm)))
    · exact (later_weight u (Fin.last (k+1))).trans
        ((congrArg (fun a => (u 0).val * a) hq).trans
          ((mul_assoc _ _ _).symm.trans
            (congrArg (fun a => a * (v (Fin.last k)).val) (step (Fin.last k)).symm)))

private lemma box_update (u : B (k+1)) (t : unitInterval) (a : S (k+1))
    (h₀ : ∀ i : Fin k, a.val i.castSucc.castSucc = (box (k+1) u).val i.castSucc.castSucc)
    (h₁ : a.val (Fin.last k).castSucc = (prefixBox u).val (Fin.last k) * (1 - t.val))
    (h₂ : a.val (Fin.last (k+1)) = (prefixBox u).val (Fin.last k) * t.val) :
    a = box (k+1) (Function.update u (Fin.last k) t) := by
  have hu : prefixBox (Function.update u (Fin.last k) t) = prefixBox u := by
    unfold prefixBox
    apply congrArg (box k)
    funext i
    exact Function.update_of_ne (Fin.castSucc_ne_last i) _ _
  obtain ⟨he,hp,hq⟩ := final_stick (Function.update u (Fin.last k) t)
  rw [hu, Function.update_self] at hp hq
  rw [hu] at he
  apply Subtype.ext
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · exact h₂.trans hq.symm
  · refine Fin.lastCases ?_ (fun l => ?_) i
    · exact h₁.trans hp.symm
    · exact (h₀ l).trans (((final_stick u).1 l).trans (he l).symm)

theorem box_lower (u : B (k+1)) :
    lower k (box (k+1) u) =
      box (k+1) (Function.update u (Fin.last k) (half₀ (u (Fin.last k)))) := by
  obtain ⟨_,hp,hq⟩ := final_stick u
  apply box_update u _ _ (lower_init _)
  · rw [lower_penult, hp, hq, half₀_val]
    ring
  · rw [lower_last, hq, half₀_val]
    ring

theorem box_upper (u : B (k+1)) :
    upper k (box (k+1) u) =
      box (k+1) (Function.update u (Fin.last k) (half₁ (u (Fin.last k)))) := by
  obtain ⟨_,hp,hq⟩ := final_stick u
  apply box_update u _ _ (upper_init _)
  · rw [upper_penult, hp, half₁_val]
    ring
  · rw [upper_last, hp, hq, half₁_val]
    ring

end HTFamily.M
