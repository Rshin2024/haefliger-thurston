import EvaluationPostPlane
/-!
# Simultaneous estimates indexed by q=(ν,i) and the five-rule input

Only the stage index i=q.2 affects the collar and the cost. The clock
may depend on both indices.
-/
noncomputable section
abbrev HaefligerThurston.DimSpace (n : ℕ) := HaefligerThurston.Factor.Coordinates.Space (Fin (n+2))
abbrev HaefligerThurston.DimGroup (n : ℕ) := HaefligerThurston.Rapid.Diff (HaefligerThurston.DimSpace n)

namespace HaefligerThurston.Post.Dimension

variable {dim : ℕ}

open MeasureTheory Evaluation.Slots Hopf Summation
variable {s₀ s t : ℝ} {N : ℕ} {hs : 0<s₀} {h : s₀<s} {k : s<t} {hN : 4<N}
  (μ : Measure (HaefligerThurston.DimSpace dim)) [μ.IsAddHaarMeasure]

def Ready (μ : Measure (HaefligerThurston.DimSpace dim)) (nMin L i : ℕ) (σ : ℝ) (M : ℕ → ℝ) (x y : (HaefligerThurston.DimGroup dim)) :=
  Admitted μ nMin L i σ M x ∧ Admitted μ nMin L i σ M y

theorem row_tags (T : Template (Fin (dim+2)) hs h k hN) (he : t ≤ 1)
    (I : Finset (Single (Fin (dim+2)) s N)) (K : Finset (Pair (Fin (dim+2)) t N)) (r nMin : ℕ)
    (hmin : Module.finrank ℝ (HaefligerThurston.DimSpace dim) + 2 ≤ 2*nMin) :
    ∃ b : Budget, r+1 ≤ b.L ∧
      ∀ σ : Row → ℝ, (∀ q, 0 < σ q) → (∀ q, σ q * b.D^(q.2+1) ≤ 1) →
      ∃ (A : Row → (HaefligerThurston.DimGroup dim) → Single (Fin (dim+2)) s N → (HaefligerThurston.DimGroup dim))
        (B : Row → (HaefligerThurston.DimGroup dim) → (HaefligerThurston.DimGroup dim) → Pair (Fin (dim+2)) t N → (HaefligerThurston.DimGroup dim)),
      ∀ (q : Row) (M : ℕ → ℝ), (∀ n, 0 ≤ M n) →
      ∀ x y, Ready μ nMin b.L q.2 (σ q) M x y →
        T.plan.PairTags I K (b.base μ nMin r q.2 (σ q) M)
          (b.tiny μ nMin r N q.2 (σ q) M) (A q) (B q) x y := by
  obtain ⟨b,hb,e⟩ := Post.stage_pair_tags μ T he I K r nMin hmin
  refine ⟨b,hb,fun σ hσ ht => ?_⟩
  choose A B q using fun i : Row => e i.2 (σ i) (hσ i) (ht i)
  exact ⟨A,B,fun i M hm x y h => q i M hm x y h.1 h.2⟩

open Hopf.Rewrite

/-- Supply only factorization, conjugation, product bounds and the
next-stage containment. The finite auxiliary tests are discharged here. -/
theorem allowed (T : Template (Fin (dim+2)) hs h k hN) (he : t ≤ 1)
    (r nMin : ℕ) (hmin : Module.finrank ℝ (HaefligerThurston.DimSpace dim) + 2 ≤ 2*nMin) :
    ∃ b : Budget, r+1 ≤ b.L ∧
      ∀ σ : Row → ℝ, (∀ q, 0 < σ q) → (∀ q, σ q * b.D^(q.2+1) ≤ 1) →
      ∃ S : Row → (HaefligerThurston.DimGroup dim) → Word (HaefligerThurston.DimGroup dim), ∀ (q : Row) (M : ℕ → ℝ), (∀ n, 0 ≤ M n) →
      ∀ (J : ℕ) (A Next small factor : (HaefligerThurston.DimGroup dim) → Prop),
      Estimates J T.plan.tests.K A Next (b.base μ nMin r q.2 (σ q) M)
        (b.tiny μ nMin r N q.2 (σ q) M) small factor →
      (∀ x, Next x → A x) →
      Rows.Allowed (T.plan.tests.book J) A Next
        (Mark (b.base μ nMin r q.2 (σ q) M) small T.plan.tests.K)
        (calls (Ready μ nMin b.L q.2 (σ q) M)) (S q) := by
  obtain ⟨b,hb,e⟩ := row_tags μ T he T.plan.tests.inputs T.plan.tests.pairs r nMin hmin
  refine ⟨b,hb,fun σ hσ ht => ?_⟩
  obtain ⟨a,f,ha⟩ := e σ hσ ht
  refine ⟨fun q x => T.plan.S (a q x),fun q M hm J A Next small factor hest hn => ?_⟩
  have hu := admitted_one μ nMin b.L q.2 (σ q) hm
  exact T.plan.tests.allowed hest hn ⟨hu,hu⟩ (ha q M hm)

end HaefligerThurston.Post.Dimension
