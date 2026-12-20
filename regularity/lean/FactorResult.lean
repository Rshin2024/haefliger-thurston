import FactorFixed
import FactorWord
import Mathlib.Tactic.FieldSimp

/-!
# Conditional small-commutator conclusion

This file supplies a common interface to the analytic estimates and
the exact word. The group may be taken to consist of diffeomorphisms
with the required enlarged support. The representation of displacements
is needed only on the specified small set and its image.
-/

noncomputable section
namespace HaefligerThurston.Factor
open Set Word

variable {E G : Type*} [AddCommGroup E] [Module ℝ E] [Group G]
  {a : Scale} {p : ℕ → Seminorm ℝ E} {T : E → E} {b : Bounds a p T}

/-- The primitive estimates are for the original finite low-frequency
word, individual patches and the indicated tame substitutions on suffixes. -/
structure Implementation (b : Bounds a p T) (Y : G) (N : ℕ → G → ℝ) where
  rep : E → G
  raw : E → List (G × G)
  patches : E → List (G × G)
  first : List G
  affine : List G
  L : ℕ → ℝ
  L1 : ∀ i, 1 ≤ L i
  N1 : ∀ i, N i 1 = 0
  split : ∀ h, p 0 h ≤ b.β → rep h = word (raw h) * fragments (patches h)
  iterate : ∀ h, p 0 h ≤ b.β → rep (T h) = Y * expanded (patches h)
  prescribed : ∀ h, p 0 h ≤ b.β →
    (raw h).map Prod.fst = first ∧ (patches h).map Prod.fst = affine
  raw_left : ∀ i, ∀ A ∈ first, N i A ≤ L i * a.δ^7
  affine_left : ∀ i, ∀ A ∈ affine, N i A ≤ L i * a.δ ∧ N i A⁻¹ ≤ L i * a.δ
  raw_right : ∀ i h, p 0 h ≤ b.β →
    ∀ z ∈ raw h, N i z.2 ≤ L i * p i h / a.δ^7
  tame : ∀ i h, p 0 h ≤ b.β → Tame (N i) (L i) (p i h) (patches h)

namespace Implementation

variable {Y : G} {N : ℕ → G → ℝ} (W : Implementation b Y N)

def entries := W.first ++ Word.fixed W.affine
def factors (h : E) := W.raw h ++ correction (W.patches h)
def constant (i : ℕ) := W.L i * (1 + cost (W.L i) W.affine.length) * b.K i

lemma exact_word {h : E} (hh : p 0 h ≤ b.β) (hf : T h = h) :
    word (W.factors h) = Y ∧ (W.factors h).map Prod.fst = W.entries ∧
    (W.factors h).length = W.first.length + 2*W.affine.length := by
  obtain ⟨hl,hp⟩ := W.prescribed h hh
  have hi := W.iterate h hh
  rw [hf] at hi
  refine ⟨recover (W.split h hh) hi, ?_, ?_⟩
  · rw [factors, List.map_append, fixed_entries, hl, hp]; rfl
  · rw [factors, List.length_append, correction_length, ← hl, ← hp,
      List.length_map, List.length_map]

lemma first_bound (i : ℕ) (A : G) (ha : A ∈ W.entries) : N i A ≤ W.L i * a.δ := by
  rcases List.mem_append.mp ha with h | h
  · have he : a.δ^7 ≤ a.δ :=
      (pow_le_pow_of_le_one a.hd.le a.δ_one (show 1 ≤ 7 by decide)).trans_eq (pow_one _)
    exact (W.raw_left i A h).trans
      (mul_le_mul_of_nonneg_left he (zero_le_one.trans (W.L1 i)))
  · obtain ⟨V,hv,hA⟩ := List.mem_flatMap.mp h
    have hb := W.affine_left i V hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl
    · exact hb.2
    · exact hb.1

lemma right_bound {h : E} (hh : p 0 h ≤ b.β) {i : ℕ} (hi : p i h ≤ b.budget i)
    (z : G × G) (hz : z ∈ W.factors h) :
    N i z.2 ≤ W.constant i * b.Y i / a.δ^8 := by
  have hd := a.hd
  have hl := W.L1 i
  have hl₀ := zero_le_one.trans hl
  have hc := cost_nn hl W.affine.length
  have hp := apply_nonneg (p i) h
  let L := W.L i * (1 + cost (W.L i) W.affine.length)
  have hL : 0 ≤ L := by unfold L; positivity
  have hb : N i z.2 ≤ L * p i h / a.δ^7 := by
    rcases List.mem_append.mp hz with hr | ht
    · apply (W.raw_right i h hh z hr).trans
      have : W.L i ≤ L := le_mul_of_one_le_right hl₀ (le_add_of_nonneg_right hc)
      gcongr
    · have hlen : (W.patches h).length = W.affine.length := by
        rw [← (W.prescribed h hh).2, List.length_map]
      have hw := (correction_bound (W.N1 i) hl hp (W.tame i h hh)).2 z ht
      rw [hlen] at hw
      apply hw.trans
      have hc' : W.L i * cost (W.L i) W.affine.length ≤ L := by unfold L; linarith
      apply le_trans (mul_le_mul_of_nonneg_right hc' hp)
      exact le_div_self (mul_nonneg hL hp) (by positivity) (pow_le_one₀ hd.le a.δ_one)
  apply hb.trans
  calc
    _ ≤ L * b.budget i / a.δ^7 := by gcongr
    _ = _ := by
      change L * (b.K i * b.Y i / a.δ) / a.δ^7 = L * b.K i * b.Y i / a.δ^8
      field_simp

/-- A choice of c independent of the order index gives the exponent 17. -/
lemma base_budget {P : ℝ} (hp : 0 < P) (hβ : b.β = a.δ^16/P)
    (hy : b.Y 0 ≤ (1/(P*b.K 0)) * a.δ^17) : b.budget 0 ≤ b.β := by
  have hk : 0 < b.K 0 := zero_lt_one.trans_le (b.K1 _)
  have hd := a.hd
  rw [hβ, Bounds.budget]
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hy hk.le) hd.le)
  exact le_of_eq (by field_simp)

end Implementation

open scoped ContDiff
namespace Jets

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {V : ℕ → Type*} [∀ k, NormedAddCommGroup (V k)] [∀ k, NormedSpace ℝ (V k)]
  [∀ k, FiniteDimensional ℝ (V k)]
  {D : ∀ k, V (k+1) →L[ℝ] X →L[ℝ] V k} {B : Set X}
  {q : ℕ → Seminorm ℝ (sections D B)} {F : sections D B → sections D B}

/-- Conditional on the indicated analytic data, all orders share one
smooth fixed point and one exact word with prescribed first entries. -/
theorem small_commutators {Y : G} {N : ℕ → G → ℝ}
    (b : Bounds a q F) (W : Implementation b Y N)
    (h0 : b.eligible 0) {P : ℝ} (hp : 0 < P) (hβ : b.β = a.δ^16/P)
    (hy : b.Y 0 ≤ (1/(P*b.K 0)) * a.δ^17)
    (hq : ∀ i, Continuous (q i))
    (hemb : ∀ k, ∃ (i : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (h : sections D B) x, ‖h.val k x‖ ≤ C * q i h)
    (ht : ContinuousOn F {h | q 0 h ≤ b.β}) :
    ∃ h : sections D B, F h = h ∧ ContDiff ℝ ∞ (h.val 0) ∧
      (∀ x, x ∉ B → h.val 0 x = 0) ∧ word (W.factors h) = Y ∧
      (W.factors h).map Prod.fst = W.entries ∧
      (W.factors h).length = W.first.length + 2*W.affine.length ∧
      ∀ z ∈ W.factors h, ∀ i, N i z.1 ≤ W.L i * a.δ ∧
        (b.eligible i → N i z.2 ≤ W.constant i * b.Y i / a.δ^8) := by
  obtain ⟨h,hf,hs,hB,hh,hq'⟩ := smooth_fixed_point b h0
    (Implementation.base_budget hp hβ hy) hq hemb ht
  obtain ⟨he,hm,hl⟩ := W.exact_word hh hf
  refine ⟨h,hf,hs,hB,he,hm,hl,?_⟩
  intro z hz i
  have ha : z.1 ∈ W.entries := hm ▸ List.mem_map_of_mem hz
  exact ⟨W.first_bound i _ ha, fun hi => W.right_bound hh (hq' i hi) z hz⟩

end Jets
end HaefligerThurston.Factor
