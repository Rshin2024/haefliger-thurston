import FiniteCritical.ConnectedWord
import FiniteCritical.WordCorollary

/-! # The local assertions in the original displacement norm -/
noncomputable section
namespace Critical
open Equiv Metric Component

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] {r : ℕ} {R : ℝ}

/-- The linear and square-root bounds use the same smallness threshold. -/
def LocalClaim (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (r : ℕ) (R : ℝ) : Prop :=
  ∃ (J : ℕ) (A : Fin J → Perm E) (c C K : ℝ),
    0 < c ∧ 0 < C ∧ 0 < K ∧
    (∀ i, Actor R (A i) ∧ A i ∈ component E r) ∧
    ∀ Y : Perm E, Y ∈ component E r →
      Shift.Supported (closedBall (0:E) 1) Y → displacement r Y ≤ c →
      (∃ B : Fin J → Perm E, Y = Word.word (List.finRange J) A B ∧
       ∀ i, Shift.Supported (closedBall (0:E) R) (B i) ∧
         B i ∈ component E r ∧ displacement r (B i) ≤ C * displacement r Y) ∧
      (∃ ps : List (Perm E × Perm E), ps.length = 4 * J ∧ Word.eval ps = Y ∧
        ∀ p ∈ ps, Shift.Supported (closedBall (0:E) R) p.1 ∧
          Shift.Supported (closedBall (0:E) R) p.2 ∧
          p.1 ∈ component E r ∧ p.2 ∈ component E r ∧
          displacement r p.1 + displacement r p.2 ≤ K * Real.sqrt (displacement r Y))

theorem IndexedLocal.claim (h : IndexedLocal E r R) (hr : 1 ≤ r) (hR : 1 < R) :
    LocalClaim E r R := by
  obtain ⟨m,A,c,C,hc,hC,hA,word⟩ := h
  let F := (List.finRange m).map A
  have ha : ∀ f ∈ F, Actor R f := by
    intro f hf
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hf
    exact (hA i).1
  obtain ⟨d,K,hd,hK,small⟩ := Word.fixed_small_at_radius r F hR ha hC
  refine ⟨m,A,min c (min d ((1/(2*K))^2)),C,2*K,
    lt_min hc (lt_min hd (by positivity)), hC, by positivity, hA,?_⟩
  intro Y hm hs hε
  have hreg := component_regular (E:=E) (r:=r) ⟨Y,hm⟩
  have hY := small_exact hs hreg.1 hreg.2
  obtain ⟨he,hd'⟩ := le_min_iff.mp hε
  obtain ⟨B,hb,eq⟩ := word _ hY.nonneg he _ hY
  refine ⟨⟨B,eq,fun i => ⟨(hb i).1.supp,(hb i).2,(hb i).1.le⟩⟩,?_⟩
  have fixed : Word.Fixed (Small r R (C * displacement r Y)) F Y := by
    refine ⟨(List.finRange m).map (fun i => (A i,B i)),?_,?_,?_⟩
    · simp [F,Function.comp_def]
    · intro p hp
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
      exact (hb i).1
    · exact (Word.eval_map _ _ _).trans eq.symm
  obtain ⟨ht,hq⟩ := le_min_iff.mp hd'
  have root : K * Real.sqrt (displacement r Y) < 1 := by
    have k := Real.sqrt_le_iff.mpr ⟨(by positivity : 0 ≤ 1/(2*K)),hq⟩
    have a := (le_div_iff₀ (by positivity : 0 < 2*K)).mp k
    linarith
  obtain ⟨ps,hlen,hb',e⟩ := small _ hY.nonneg ht _ hs fixed
  refine ⟨ps,by simpa [F] using hlen,e,?_⟩
  intro p hp
  obtain ⟨h₁,h₂⟩ := hb' p hp
  exact ⟨h₁.supp,h₂.supp,small_mem hr h₁ root,small_mem hr h₂ root,
    (add_le_add h₁.le h₂.le).trans_eq (by ring)⟩

end Critical
