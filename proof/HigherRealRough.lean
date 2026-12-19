import HigherRealStep

/-! Assemble the specialized natural rows, then use the actual
WeightedCE geometric series and support-correction framework. -/

noncomputable section
namespace HaefligerThurston.WeightedCE
open Module ExteriorAlgebra Pinned Pinned.Universal Words Grading

variable {M : Type} [LieRing M] [LieAlgebra ℚ M] {I O J : Submodule ℚ M}
    {L : ℤ → Type} [∀ b, LieRing (L b)] [∀ b, LieAlgebra ℚ (L b)]
    {P B : ∀ b, Submodule ℚ (L b)} {R : Type} [Fintype R] [DecidableEq R]
    {G : Grading M} (S : ∀ b, Semidirect (P b) (B b))
    {Q : ∀ b, Preliminary I O J (B b)} {D : ChartLetters (P:=P) G Q R}

namespace PolynomialRow

def table (R : Type) [DecidableEq R] [Fintype R] (q : ℕ) : Table R (Fin q) :=
  Classical.choose (horizontal_exists R (Fin q))

lemma works (R : Type) [DecidableEq R] [Fintype R] (q : ℕ) : Works (table R q) :=
  Classical.choose_spec (horizontal_exists R (Fin q))

variable (A : ∀ q, PolynomialRow D q)

def horizontalMap (b : ℤ) : End ℚ (E (L b)) :=
  (S b).assemble (Fintype.card R) (fun q => (A q).op S (table R q) b)

lemma contraction (b : ℤ) : Horizontal (S b) (Fintype.card R) (horizontalMap S A b) := by
  intro q i hi z hz
  have hq : q < Fintype.card R := by omega
  obtain ⟨hm,he⟩ := (A q).horizontal S _ (works R q) b i hi z hz
  unfold horizontalMap
  rw [(S b).assemble_bi _ hq hz]
  refine ⟨hm,?_⟩
  cases i with
  | zero =>
    rw [bi_zero] at hz
    rw [(S b).hor_B hz,map_zero] at he ⊢
    exact he
  | succ i =>
    rw [(S b).assemble_bi _ hq ((S b).hor_mem hz)]
    exact he

lemma horizontal_step :
    FiniteStep (D.labels S) (Fintype.card R) (horizontalMap S A) := by
  intro j q h
  have hq : q < Fintype.card R := by omega
  obtain ⟨s,d,hd,hs,hstep⟩ := (A q).step S _ (works R q).1 j
  refine ⟨s,d,hd,hs,?_⟩
  intro b hb r _ w hw v hv
  rw [horizontalMap,(S b).assemble_bi _ hq ((D.labels S).page_bi hw hv)]
  exact hstep b hb r w hw v hv

def total (b : ℤ) : End ℚ (E (L b)) := series (horizontalMap S A b) (Fintype.card R)

lemma total_id (b : ℤ) (p : ℕ) (hp : p < Fintype.card R) {z : E (L b)}
    (hz : z ∈ W (B b) (p+1)) :
    d (total S A b z) + total S A b (d z) = z ∧ total S A b z ∈ marked (B b) (p+1) := by
  have H := contraction S A b
  have a : z ∈ bi (P b) (B b) 0 (p+1) := by rwa [bi_zero]
  refine ⟨H.series_identity (by omega) hp a,?_⟩
  unfold total
  simpa only [Nat.zero_add] using H.series_support (Fintype.card R) (by omega) a

lemma uniform_raw :
    ∃ C : ℤ, 1 ≤ C ∧ ∀ k < Fintype.card R, RawBound G C k (fun b => (Q b).raw (total S A b)) := by
  let n := Fintype.card R
  have each (k : ℕ) : ∃ C : ℤ, 1 ≤ C ∧ (k < n → Within (D.labels S) (D.labels S).empty k (k+2)
      (afterSeries Q (horizontalMap S A) n) C) := by
    by_cases h : k < n
    · have e := series_safe (j := (D.labels S).empty) (q := k) (horizontal_step S A)
        (contraction S A) n (by rw [(D.labels S).deg_empty];change 0+(k+1) ≤ n;omega)
      rw [(D.labels S).deg_empty,Nat.zero_add] at e
      obtain ⟨C,hC,a⟩ := e
      exact ⟨C,hC,fun _ => a⟩
    · exact ⟨1,le_rfl,fun e => (h e).elim⟩
  choose c hc g using each
  obtain ⟨p,_,hmax⟩ := Finset.exists_max_image (Finset.range (n+1)) c
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  refine ⟨c p,hc p,?_⟩
  intro k hk b hb w hw z hz
  have hk' : k < n := hk
  have q := (g k hk').weaken (hmax k (Finset.mem_range.mpr (by omega)))
  exact q b hb _ le_rfl w hw _ ((D.labels S).page_start hb hz)

include A S in
theorem rough : Rough G I O J (Fintype.card R) := by
  obtain ⟨C,hC,bound⟩ := uniform_raw S A
  refine ⟨C,hC,?_⟩
  intro b hb
  let U := total S A b
  have e (p : ℕ) (hp : p < Fintype.card R) (w) (hw : w ∈ W (B b) (p+1)) :=
    total_id S A b p hp hw
  refine ⟨overwrite 0 ((Q b).raw U) 0,overwrite_zero _,normalize_move ?_,raw_window bound hb,?_⟩
  · intro k hk hn z hz
    cases k with
    | zero => omega
    | succ p => exact (Q b).raw_mem U hz (fun w hw => (e p (by omega) _ hw).2)
  · intro k hk hn z hz
    cases k with
    | zero => omega
    | succ p =>
      rw [(Q b).raw_normalized U hz]
      exact (Q b).raw_residual U hz (e p (by omega))

end PolynomialRow
end HaefligerThurston.WeightedCE
