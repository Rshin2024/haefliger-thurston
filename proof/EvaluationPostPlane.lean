import EvaluationPostAccept
/-!
# Stage-ready PairTags with the same Sobolev order on the two sides
-/
noncomputable section
namespace HaefligerThurston.Post
open Smooth Width Rapid MeasureTheory Evaluation.Slots Hopf
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {s₀ s t : ℝ} {N : ℕ} {hs : 0<s₀} {h : s₀<s} {k : s<t} {hN : 4<N}
  (μ : Measure (Space ι)) [μ.IsAddHaarMeasure]

def Budget.valid (b : Budget) (i : ℕ) (σ : ℝ) := 0 < σ ∧ σ * b.D^(i+1) ≤ 1

lemma Budget.le_one {b : Budget} {i : ℕ} {σ : ℝ} (h : b.valid i σ) : σ ≤ 1 :=
  (le_mul_of_one_le_right h.1.le (one_le_pow₀ b.Done)).trans h.2

omit [Nonempty ι] [μ.IsAddHaarMeasure] in
lemma admitted_one (nMin L i : ℕ) (σ : ℝ) {M : ℕ → ℝ} (hm : ∀ n, 0 ≤ M n) :
    Admitted μ nMin L i σ M 1 :=
  ⟨fun _ _ => rfl,by rw [gauge_one];positivity,fun n _ => by rw [Tame.sob_one];exact hm _⟩

/-- The constants are chosen before i, σ, the envelope M and the actual
maps. The operator A only sees a unary input, including at x*y. -/
theorem stage_pair_tags (T : Template ι hs h k hN) (he : t ≤ 1)
    (I : Finset (Single ι s N)) (K : Finset (Pair ι t N)) (r nMin : ℕ)
    (hmin : Module.finrank ℝ (Space ι) + 2 ≤ 2*nMin) :
    ∃ b : Budget, r+1 ≤ b.L ∧
      ∀ (i : ℕ) (σ : ℝ), 0 < σ → σ * b.D^(i+1) ≤ 1 →
      ∃ (A : GroupOf ι → Single ι s N → GroupOf ι)
        (B : GroupOf ι → GroupOf ι → Pair ι t N → GroupOf ι),
      ∀ M : ℕ → ℝ, (∀ n, 0 ≤ M n) →
      ∀ x y, Admitted μ nMin b.L i σ M x → Admitted μ nMin b.L i σ M y →
        T.plan.PairTags I K (b.base μ nMin r i σ M) (b.tiny μ nMin r N i σ M) A B x y := by
  obtain ⟨c⟩ := comparison μ hmin
  obtain ⟨q,f,J,hj,tags⟩ := pair_tags T he I K r nMin
  let b := c.configure q f hj
  refine ⟨b,q.enough,fun i σ hσ ht => ?_⟩
  let p : Param := ⟨σ,hσ,Budget.le_one (b:=b) (i:=i) ⟨hσ,ht⟩⟩
  obtain ⟨A,B,hb⟩ := tags (stageRadius i) (fourth p) (stageWidth i)
    (q.applies (σ:=p) i ht)
  refine ⟨A,B,fun M hM x y hx hy => ?_⟩
  have e := hb (c.adapted M) (b.high μ nMin i p.val M)
    (c.accepts q f hj hM) x y (c.inputs (σ:=p) hM hx hy) (c.original q f hj hM hx)
  change T.plan.PairTags I K (Base _ _ _ _ (b.high μ nMin i p.val M))
    (Residue _ _ _ _ _ b.J (b.high μ nMin i p.val M)) A B x y at e
  rw [base_fourth,tiny_fourth] at e
  exact e

namespace Plane
abbrev E := Space (Fin 2)
abbrev G := GroupOf (Fin 2)
variable (μ : Measure E) [μ.IsAddHaarMeasure]

theorem pair_tags (T : Template (Fin 2) hs h k hN) (he : t ≤ 1)
    (I : Finset (Single (Fin 2) s N)) (K : Finset (Pair (Fin 2) t N)) (r nMin : ℕ)
    (hmin : 2 ≤ nMin) :
    ∃ b : Budget, r+1 ≤ b.L ∧
      ∀ (i : ℕ) (σ : ℝ), 0 < σ → σ * b.D^(i+1) ≤ 1 →
      ∃ (A : G → Single (Fin 2) s N → G) (B : G → G → Pair (Fin 2) t N → G),
      ∀ M : ℕ → ℝ, (∀ n, 0 ≤ M n) →
      ∀ x y, Admitted μ nMin b.L i σ M x → Admitted μ nMin b.L i σ M y →
        T.plan.PairTags I K (b.base μ nMin r i σ M) (b.tiny μ nMin r N i σ M) A B x y := by
  apply stage_pair_tags μ T he I K r nMin
  rw [finrank_euclideanSpace,Fintype.card_fin]
  omega

end Plane
end HaefligerThurston.Post
