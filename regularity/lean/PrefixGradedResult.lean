import PrefixGradedFlow
/-!
# Actual errors for a graded BCH multiplication and the formal inverse log

The negative-flow sign and the reversed pullback order have been checked
against the associative exponential in HopfBCH. Uniform polynomial costs
are on all families of inputs, with no small-clock condition beyond t≤1
for the formal-to-actual precision comparison.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded
open Smooth Polynomial Finset Torus
open scoped Topology ContDiff
variable {P ι : Type} [Fintype ι] [DecidableEq ι] {N n : ℕ} {s : Parameters P ι N}
  {U W : V P ι}

lemma short_delta (n : ℕ) (U : V P ι) :
    Evaluation.Close X (n+1) (delta n (short (n+1) U)) (delta n U) :=
  Evaluation.disp_close (Evaluation.Poly.flat _) (trunc_close (n+1) U) _

namespace Vector
variable (u : Vector s 1 U)
include u

lemma product_coordinate (w : Vector s 1 W) (n : ℕ) (i : ι) :
    Within s (n+2) (fun p x => omega (active s U p) (omega (active s W p) x) i)
      (fun p x => omega (active s (Graded.short (n+1) (combine n U W)) p) x i) := by
  have hv := (u.combined w n).short (n+1)
  have he := (combined_cong n U W i).trans ((short_delta n (combine n U W) i).symm)
  have h := Within.poly (u.composed w n i) (hv.disp n i) he
  exact (u.composition w n i).trans
    (((Within.refl s (n+2) (fun _ x => x i)).add h.scale).trans (hv.coordinate n i).symm)

lemma logarithm_coordinate (n : ℕ) (i : ι) :
    Within s (n+2) (fun p x => x i + s.t p * read s (U i) p x)
      (fun p x => omega (active s (Graded.short (n+1) (inverseLog n U)) p) x i) := by
  have hv := (u.logarithm n (n+1)).short (n+1)
  have he := (short_delta n (inverseLog n U) i).trans (log_cong n U i)
  have h := Within.poly (hv.disp n i) (u i) he
  exact ((Within.refl s (n+2) (fun _ x => x i)).add h.symm.scale).trans (hv.coordinate n i).symm

end Vector

variable {s₀ : Parameters P ι (n+2)} {F : P → Torus.Field ι}

lemma uniform {Z : V P ι} (h : Vector s₀ 1 Z)
    (e : ∀ i, Within s₀ (n+2) (fun p x => F p x i)
      (fun p x => omega (active s₀ (short (n+1) Z) p) x i)) :
    ∃ B, Cost s₀ B ∧ ∀ p, Represents (s₀.t p) (s₀.H p) (s₀.h p) (B p) (n+2)
      (unpack (n+2) Z p) (F p) := by
  obtain ⟨A,hA,ha⟩ := h.effective
  obtain ⟨B,hB,hb⟩ := Within.vector (F:=F)
    (G:=fun p => omega (active s₀ (short (n+1) Z) p)) e
  refine ⟨_,hA.add hB,fun p => ⟨(ha p).enlarge (s₀.pos p).le
    (le_add_of_nonneg_right (hB.nn p)),?_⟩⟩
  rw [total_unpack]
  exact (hb p).mono (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hA.nn p))
    (pow_nonneg (s₀.pos p).le _))

theorem product (u : Vector s₀ 1 U) (w : Vector s₀ 1 W) :
    ∃ B, Cost s₀ B ∧ ∀ p, Represents (s₀.t p) (s₀.H p) (s₀.h p) (B p) (n+2)
      (unpack (n+2) (combine n U W) p) (omega (active s₀ U p) ∘ omega (active s₀ W p)) :=
  uniform (u.combined w n) (u.product_coordinate w n)

theorem logarithm (u : Vector s₀ 1 U) :
    ∃ B, Cost s₀ B ∧ ∀ p, Represents (s₀.t p) (s₀.H p) (s₀.h p) (B p) (n+2)
      (unpack (n+2) (inverseLog n U) p) (id + active s₀ U p) := by
  apply uniform (Z:=inverseLog n U) (u.logarithm n (n+1))
  intro i
  simp only [Pi.add_apply,PiLp.add_apply,id_eq,active_component]
  exact u.logarithm_coordinate n i

end HaefligerThurston.Prefix.Graded
