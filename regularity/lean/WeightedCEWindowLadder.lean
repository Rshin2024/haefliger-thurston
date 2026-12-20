import WeightedCEWindowStep

/-!
# The weighted separated-support ladder

For a fresh support pair at each rung the loss factors multiply.
The recursion solves for the smallest required exponent at the end
and uses the next loss factor to set the preceding scale.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open Grading

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {G : Grading L}
  {n k j : ℕ} {I A J O T : Submodule ℚ L}

def UniformSeparated (G : Grading L) (I O T : Submodule ℚ L) (n j : ℕ) : Prop :=
  ∃ C : ℤ, 1 ≤ C ∧ ∀ b : ℤ, 1 ≤ b → ∃ H : E L →ₗ[ℚ] E L,
    H 1 = 0 ∧ Moves T T n H ∧ Window G (C*b) b n H ∧
    ∀ k ≤ n, ∀ z ∈ filt I O k j, d (H z) + H (d z) = z

lemma separated_zero : UniformSeparated G I O T n 0 := by
  refine ⟨1,le_rfl,fun _ _ => ⟨0,rfl,fun _ _ _ _ => Submodule.zero_mem _,Window.zero,?_⟩⟩
  intro k _ z hz
  rw [filt_zero,Submodule.mem_bot] at hz
  subst z
  simp

theorem separated_succ (si : Stable I) (sj : Stable J) (so : Stable O) (st : Stable T)
    (di : Distant I O) (dj : Distant J O)
    (first : ∃ C : ℤ, 1 ≤ C ∧ ∀ b : ℤ, 1 ≤ b → ∃ S : LocalStep I A J O n,
      S.h 1 = 0 ∧ Moves T T (n+1) S.h ∧ Window G (C*b) b (n+1) S.h)
    (next : UniformSeparated G J O T (n+1) j) :
    UniformSeparated G I O T (n+1) (j+1) := by
  obtain ⟨C,hC,f⟩ := first
  obtain ⟨D,hD,g⟩ := next
  refine ⟨C*D,one_le_mul_of_one_le_of_one_le hC hD,?_⟩
  intro b hb
  have hDb := one_le_mul_of_one_le_of_one_le hD hb
  obtain ⟨S,s0,m,s⟩ := f (D*b) hDb
  obtain ⟨H,h0,o,w,c⟩ := g b hb
  have e := le_mul_of_one_le_left (by omega : 0 ≤ D*b) hC
  rw [mul_assoc]
  refine ⟨thenCorrect S.h H,thenCorrect_one s0 h0,move_correct m o le_rfl st st,
    s.correct (by omega) (by omega) e w (le_mul_of_one_le_left (by omega) hD),?_⟩
  intro k hk z hz
  exact thenCorrect_identity z (c k hk _ (S.lower di dj si sj so hk hz))

variable {R : Type} [LinearOrder R] [DenselyOrdered R]
  {F : R → Submodule ℚ L} {s t stop : R}

structure Corridor (G : Grading L) (F : R → Submodule ℚ L) (stop t : R)
    (O : Submodule ℚ L) : Prop where
  end_lt : stop < t
  mono : Monotone F
  stable : ∀ a, Stable (F a)
  outer : Stable O
  far : ∀ a < stop, Distant (F a) O
  split : ∀ a b, a < b → b < stop → ∃ θ : L →ₗ[ℚ] L,
    G.Graded θ ∧ (∀ x, θ x ∈ F b) ∧ (∀ x ∈ F a, θ x = x) ∧ (∀ x ∈ O, θ x = 0)

namespace Corridor

variable (Q : Corridor G F stop t O)
include Q

theorem ladder (lower : ∀ a b, a < b → UniformLocal G (F a) (F b) n)
    (hs : s < stop) (j : ℕ) : UniformSeparated G (F s) O (F t) (n+1) j := by
  induction j generalizing s with
  | zero => exact separated_zero
  | succ j ih =>
    obtain ⟨a,sa,au⟩ := exists_between hs
    obtain ⟨b,ab,bu⟩ := exists_between au
    obtain ⟨θ,hθ,land,fix,kill⟩ := Q.split s a sa au
    have e := uniform_step (lower a b ab) (Q.mono sa.le) (Q.mono ab.le)
      (Q.mono (bu.trans Q.end_lt).le) hθ land fix kill
    exact separated_succ (Q.stable s) (Q.stable b) Q.outer (Q.stable t)
      (Q.far s hs) (Q.far b bu) e (ih bu)

end Corridor

/-- Properties of the uncorrected map πU. Its residual is allowed to be
arbitrary in the indicated separated subspace. -/
def Rough (G : Grading L) (I O J : Submodule ℚ L) (n : ℕ) : Prop :=
  ∃ C : ℤ, 1 ≤ C ∧ ∀ b : ℤ, 1 ≤ b → ∃ H : E L →ₗ[ℚ] E L,
    H 1 = 0 ∧ Moves I J n H ∧ Window G (C*b) b n H ∧
    ∀ k, 1 ≤ k → k ≤ n → ∀ z ∈ W I k, residual d H z ∈ filt I O k k

theorem rough_correct (si : Stable I) (sj : Stable J) (ij : I ≤ J)
    (first : Rough G I O J n) (next : UniformSeparated G I O J n n) :
    UniformLocal G I J n := by
  obtain ⟨C,hC,f⟩ := first
  obtain ⟨D,hD,g⟩ := next
  refine ⟨C*D,one_le_mul_of_one_le_of_one_le hC hD,?_⟩
  intro b hb
  have hDb := one_le_mul_of_one_le_of_one_le hD hb
  obtain ⟨H,h0,m,w,r⟩ := f (D*b) hDb
  obtain ⟨K,k0,o,v,c⟩ := g b hb
  have e := le_mul_of_one_le_left (by omega : 0 ≤ D*b) hC
  rw [mul_assoc]
  refine ⟨thenCorrect H K,thenCorrect_one h0 k0,?_,
    w.correct (by omega) (by omega) e v (le_mul_of_one_le_left (by omega) hD)⟩
  intro k hp hk z hz
  exact ⟨thenCorrect_identity z (c k hk _ (filt_mono hk (r k hp hk z hz))),
    move_correct m o ij si sj _ hk z hz⟩

theorem weighted_support_induction
    (input : ∀ s t, s < t → ∃ stop, s < stop ∧ ∃ O,
      Corridor G F stop t O ∧ Rough G (F s) O (F t) n) :
    ∀ s t, s < t → UniformLocal G (F s) (F t) n := by
  suffices aux : ∀ m ≤ n, ∀ s t, s < t → UniformLocal G (F s) (F t) m from aux n le_rfl
  intro m
  induction m with
  | zero =>
    intro _ s t _
    refine ⟨1,le_rfl,fun _ _ => ⟨0,rfl,?_,Window.zero⟩⟩
    intro k hk hk'; omega
  | succ m ih =>
    intro hm s t hst
    obtain ⟨u,hu,O,q,rough⟩ := input s t hst
    have first : Rough G (F s) O (F t) (m+1) := by
      obtain ⟨C,hC,f⟩ := rough
      refine ⟨C,hC,?_⟩
      intro b hb
      obtain ⟨H,h0,M,w,r⟩ := f b hb
      exact ⟨H,h0,fun _ hk => M _ (hk.trans hm),w.restrict hm,fun _ hp hk => r _ hp (hk.trans hm)⟩
    exact rough_correct (q.stable s) (q.stable t) (q.mono hst.le) first
      (q.ladder (ih (by omega)) hu (m+1))

end
end HaefligerThurston.WeightedCE
