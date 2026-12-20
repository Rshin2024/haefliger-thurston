import FiniteCritical.WordBoth
import FiniteCritical.CalculusCompressWord
import FiniteCritical.Iterate

/-!
# The small-small corollary at a prescribed radius

The change of radius follows the power splitting. Thus the number
of brackets remains exactly four times the original count.
-/

noncomputable section
namespace Critical.Word

open Equiv Metric
open scoped commutatorElement

variable {G : Type*} [Group G]

theorem eval_conj (g : G) (ps : List (G × G)) :
    eval (ps.map fun p => (g*p.1*g⁻¹,g*p.2*g⁻¹)) = g * eval ps * g⁻¹ := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.map_cons,eval_cons,ih,eval_cons]
    simp [commutatorElement_def,mul_assoc]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {R R₀ D : ℝ} {r : ℕ}

theorem compress_both (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (r : ℕ) (R₀ : ℝ) (hR : 1 < R) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ a : ℝ, a ≤ 1 → ∀ m : ℕ, ∀ z : Perm E,
      Shift.Supported (closedBall (0:E) 1) z →
      Both r R₀ a m z → Both r R (C*a) m z := by
  obtain ⟨g,C,hC,_,hfix,_,hsmall⟩ := Calculus.compression E r R₀ hR
  refine ⟨C,hC,?_⟩
  rintro a ha m z hz ⟨ps,hl,hp,rfl⟩
  refine ⟨ps.map fun p => (g*p.1*g⁻¹,g*p.2*g⁻¹),?_,?_,(eval_conj _ _).trans (hfix _ hz)⟩
  · rwa [List.length_map]
  · intro p h
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    exact ⟨hsmall a ha _ (hp q hq).1,hsmall a ha _ (hp q hq).2⟩

variable [Nontrivial E]

theorem fixed_small_at_radius (r : ℕ) (F : List (Perm E)) (hR : 1 < R)
    (hF : ∀ f ∈ F, Actor R₀ f) (hD : 0 < D) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ c → ∀ z : Perm E,
      Shift.Supported (closedBall (0:E) 1) z →
      Fixed (Small r R₀ (D*ε)) F z → Both r R (C*√ε) (4*F.length) z := by
  let S := max R₀ 0
  have he : R₀ ≤ S := le_max_left _ _
  obtain ⟨c,B,hc,hB,h⟩ := fixed_small_both r F (le_max_right R₀ 0)
    (fun f hf => (hF f hf).mono he) hD
  obtain ⟨K,hK,k⟩ := compress_both E r (3*S+2) hR
  have hk := zero_lt_one.trans_le hK
  refine ⟨min c ((1/B)^2),K*B,lt_min hc (by positivity),mul_pos hk hB,?_⟩
  intro ε hε hε' z hz hb
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hε'
  have hs : √ε ≤ 1/B := Real.sqrt_le_iff.mpr ⟨by positivity,h₂⟩
  have hs' : B*√ε ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ hB).mp hs
  rw [mul_assoc]
  exact k _ hs' _ _ hz (h ε hε h₁ z (hb.mono (fun _ h => h.mono he le_rfl)))

/-- Section 10 of Perfectness.tex. Each entry has size at most C sqrt(a),
so the sum of the two entry sizes is bounded by 2C sqrt(a). -/
theorem corollary_small (localGen : FixedLocal E r) (hR : 1 < R) :
    ∃ (m : ℕ) (c C : ℝ), 0 < c ∧ 0 < C ∧ ∀ a : ℝ, 0 ≤ a → a ≤ c → ∀ f : Perm E,
      Small r 1 a f → Both r R (C*√a) m f := by
  obtain ⟨R₀,D,d,F,_,hD,hd,hF,hw⟩ := localGen
  obtain ⟨c,C,hc,hC,h⟩ :=
    fixed_small_at_radius r F hR hF (zero_lt_one.trans_le hD)
  refine ⟨4*F.length,min d c,C,lt_min hd hc,hC,?_⟩
  intro a ha ha' f hf
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ha'
  exact h _ ha h₂ f hf.supp (hw _ ha h₁ f hf)

end Critical.Word
