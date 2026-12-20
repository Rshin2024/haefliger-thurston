import PrefixGradedFiber
import PrefixInverse
/-!
# Actual products and initial representatives

Combining inputs computes the pointwise BCH polynomial, independently
of any family in which they occur. The logarithm uses the formal inverse
in ordinary degree, specialized to the normalized displacement field.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded
open Smooth Polynomial Finset Torus
open scoped Topology ContDiff
variable {P ι : Type} [Fintype ι] [DecidableEq ι] {N n : ℕ} {s : Parameters P ι N}
    {s₀ : Parameters P ι (n+2)} {J K : P → Jet ι} {F g j : P → Torus.Field ι}

omit [DecidableEq ι] in
lemma replace {t H h R B S : ℝ} {Z : Jet ι} {g j : Torus.Field ι} (ht : 0 ≤ t)
    (hb : 0 ≤ B) (he : Near (t^N*B) g j) (hr : Represents t H h R N Z j)
    (hS : R+B ≤ S) : Represents t H h S N Z g := by
  refine ⟨hr.toEffective.enlarge ht ((le_add_of_nonneg_right hb).trans hS),?_⟩
  apply (he.trans hr.close).mono
  rw [←mul_add,add_comm]
  exact mul_le_mul_of_nonneg_left hS (pow_nonneg ht _)

theorem actual_product (u : Inputs s₀ J) (w : Inputs s₀ K)
    (he : ∀ p, Represents (s₀.t p) (s₀.H p) (s₀.h p) (s₀.R p) (n+2) (J p) (g p))
    (hf : ∀ p, Represents (s₀.t p) (s₀.H p) (s₀.h p) (s₀.R p) (n+2) (K p) (j p)) :
    ∃ B, Cost s₀ B ∧ ∀ p, gentle ι (n+2) (s₀.H p) (s₀.t p) (s₀.R p) →
      Represents (s₀.t p) (s₀.H p) (s₀.h p) (B p) (n+2) (bch n (J p) (K p)) (g p ∘ j p) := by
  obtain ⟨A,hA,h⟩ := product u.vector w.vector
  have h₃ := (Cost.const s₀ (by norm_num : (0:ℝ) ≤ 3)).mul (Cost.allowance s₀)
  refine ⟨_,hA.add h₃,fun p hp => ?_⟩
  have hw := h p
  rw [unpack_bch,u.actuated,w.actuated] at hw
  have hl := (u.controlled p).gentle_lip (s₀.pos p) (s₀.unit p) (s₀.posR p).le
    (s₀.bigH p) s₀.hN hp
  have hm := product_near (total_regular _ (u.controlled p).regular) hl (he p).close (hf p).close
  exact replace (s₀.pos p).le (h₃.nn p) (hm.mono (le_of_eq (by ring))) hw le_rfl

theorem product_symmetry (u : Inputs s₀ J) (w : Inputs s₀ K) (p : P) (a : ℕ)
    (v : Space ι) (hv : v ∈ s₀.sym p) : Torus.Invariant v (bch n (J p) (K p) a) := by
  rw [←unpack_bch n J K p]
  exact (u.vector.combined w.vector n).unpack_fixed p a v hv

structure Seed (s : Parameters P ι N) (F : P → Torus.Field ι) : Prop where
  cube : ∀ p, Cube (s.h p) (F p)
  bound : ∃ A, Cost s A ∧ ∀ p i k, ‖modes (F p) i k‖ ≤ A p
  fixed : ∀ p v, v ∈ s.sym p → Torus.Invariant v (F p)

namespace Seed
variable (u : Seed s F)
include u

lemma vector : Vector s 1 (constantInput F) := by
  obtain ⟨A,hA,ha⟩ := u.bound
  intro i
  apply Good.constant
  refine ⟨A,hA,fun p => ?_⟩
  have h := u.cube p
  have e : (component (F p) i).val = fun x => F p x i := funext (component_apply h.toRegular i)
  have eh : hat (component (F p) i) = modes (F p) i := by
    have he : lift (component (F p) i) = col (F p) i :=
      funext fun x => congrArg Complex.ofReal (component_apply h.toRegular i x)
    rw [hat,he];rfl
  refine ⟨?_,?_,?_⟩
  · intro v x;dsimp only;rw [e];exact congrArg (fun y : Space ι => y i) (h.per v x)
  · intro v hv x;dsimp only;rw [e];exact congrArg (fun y : Space ι => y i) (u.fixed p v hv x)
  · dsimp only;rw [eh]
    refine ⟨ha p i,fun k hk => ?_,fun k hk => ?_⟩
    · rw [Nat.cast_one,one_mul] at hk
      rw [h.vanish i k hk,norm_zero]
      exact mul_nonneg (pow_nonneg (s.pos p).le _) (hA.nn p)
    · rw [Nat.cast_one,one_mul] at hk
      exact h.vanish i k ((s.outer p).trans_lt hk)

lemma field (p : P) : active s (constantInput F) p = s.t p • F p := by
  funext x;ext i
  rw [active_component,read,constantInput,eval_C,Pi.smul_apply,PiLp.smul_apply,smul_eq_mul]
  rw [component_apply (u.cube p).toRegular]

end Seed

theorem initial (u : Seed s₀ F)
    (he : ∀ p, Near ((s₀.t p)^(n+2)*s₀.R p) (g p) (id + s₀.t p • F p)) :
    ∃ B, Cost s₀ B ∧ ∀ p, Represents (s₀.t p) (s₀.H p) (s₀.h p) (B p) (n+2)
      (logAt n (F p)) (g p) := by
  obtain ⟨A,hA,h⟩ := logarithm u.vector
  refine ⟨_,hA.add (Cost.allowance s₀),fun p => ?_⟩
  have hw := h p
  rw [unpack_log,u.field] at hw
  exact replace (s₀.pos p).le (s₀.posR p).le (he p) hw le_rfl

theorem initial_symmetry (u : Seed s₀ F) (p : P) (a : ℕ) (v : Space ι)
    (hv : v ∈ s₀.sym p) : Torus.Invariant v (logAt n (F p) a) := by
  rw [←unpack_log n F p]
  exact (u.vector.logarithm n (n+1)).unpack_fixed p a v hv

end HaefligerThurston.Prefix.Graded
