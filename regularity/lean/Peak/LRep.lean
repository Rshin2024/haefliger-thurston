import Peak.LRepCore
import Peak.LGate
import Mathlib.Tactic.Positivity

/-!
# Nonzero gate patterns determine equivalence classes

For a fixed point and frequency band, the normalized distances satisfy the
triangle inequality. A true bit forces distance below two, and a false bit
forces distance above four. This gap gives transitivity, even though the
input to the gates is capped at eight.
-/

namespace Peak.Layer

variable {d : Shape} {ι : Type} {n k : ℕ} {f : ι → D d} {y : E d}
    {b : ι × ι → Bool}

theorem accepted_equivalence (h : ∀ a, gate (b a) (input n k f y a) ≠ 0) :
    Equivalence (fun i j => b (i,j) = true) := by
  let c := band n k / ((n : ℝ) + 1)
  have hc : 0 ≤ c := by unfold c band wh; positivity
  have near (i j : ι) (e : b (i,j) = true) : c * dist (f i y) (f j y) < 2 := by
    have hg := h (i,j)
    rw [e] at hg
    have hm : min 8 (c * dist (f i y) (f j y)) < 2 := gate_near hg
    exact (min_lt_iff.mp hm).resolve_left (by norm_num)
  have below (i j : ι) (hd : c * dist (f i y) (f j y) ≤ 4) : b (i,j) = true := by
    cases e : b (i,j) with
    | true => rfl
    | false =>
      have hg := h (i,j)
      rw [e] at hg
      have hm : 4 < min 8 (c * dist (f i y) (f j y)) := gate_far hg
      exact False.elim (hd.not_gt (hm.trans_le (min_le_right _ _)))
  constructor
  · intro i
    exact below i i (by rw [dist_self,mul_zero]; norm_num)
  · intro i j hij
    apply below j i
    rw [dist_comm]
    exact (near i j hij).le.trans (by norm_num)
  · intro i j l hij hjl
    apply below i l
    have ht := mul_le_mul_of_nonneg_left (dist_triangle (f i y) (f j y) (f l y)) hc
    rw [mul_add] at ht
    linarith [near i j hij, near j l hjl]

/-- The chosen representatives coincide precisely on the accepted near pairs. -/
theorem rep_iff (h : ∀ a, gate (b a) (input n k f y a) ≠ 0) (i j : ι) :
    rep b i = rep b j ↔ b (i,j) = true :=
  rep_of_equivalence (accepted_equivalence h) i j

end Peak.Layer
