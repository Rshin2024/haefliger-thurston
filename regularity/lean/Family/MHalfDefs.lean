import FiniteCritical.HurBox
import FiniteCritical.HurFaces
import Mathlib.Tactic.Linarith

/-! Barycentric coordinates for bisection of the last edge. -/
noncomputable section
namespace HTFamily.M
open FiniteOrderTools.Hur

variable {k : ℕ}

/-- Append the last two coordinates to a prefix of barycentric weights. -/
def halfSimplex (v : Fin k → ℝ) (a b : ℝ) (hv : ∀ i, 0 ≤ v i)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : (∑ i, v i) + a + b = 1) : S (k+1) := by
  refine ⟨Fin.snoc (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) v a) b, ?_, ?_⟩
  · intro i
    cases i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using hb
    | cast i =>
      rw [Fin.snoc_castSucc]
      cases i using Fin.lastCases with
      | last => simpa only [Fin.snoc_last] using ha
      | cast i => simpa only [Fin.snoc_castSucc] using hv i
  · rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hs

def lower (k : ℕ) (s : S (k+1)) : S (k+1) := by
  refine halfSimplex (fun i : Fin k => s.val i.castSucc.castSucc)
    (s.val (Fin.last k).castSucc + s.val (Fin.last (k+1)) / 2)
    (s.val (Fin.last (k+1)) / 2) (fun _ => s.property.1 _)
    (add_nonneg (s.property.1 _) (div_nonneg (s.property.1 _) zero_le_two))
    (div_nonneg (s.property.1 _) zero_le_two) ?_
  have h := s.property.2
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
  linarith only [h]

def upper (k : ℕ) (s : S (k+1)) : S (k+1) := by
  refine halfSimplex (fun i : Fin k => s.val i.castSucc.castSucc)
    (s.val (Fin.last k).castSucc / 2)
    (s.val (Fin.last k).castSucc / 2 + s.val (Fin.last (k+1)))
    (fun _ => s.property.1 _) (div_nonneg (s.property.1 _) zero_le_two)
    (add_nonneg (div_nonneg (s.property.1 _) zero_le_two) (s.property.1 _)) ?_
  have h := s.property.2
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h
  linarith only [h]

lemma lower_init (s : S (k+1)) (i : Fin k) :
    (lower k s).val i.castSucc.castSucc = s.val i.castSucc.castSucc := by
  simp [lower, halfSimplex]

lemma lower_penult (s : S (k+1)) :
    (lower k s).val (Fin.last k).castSucc =
      s.val (Fin.last k).castSucc + s.val (Fin.last (k+1)) / 2 := by
  simp [lower, halfSimplex]

lemma lower_last (s : S (k+1)) :
    (lower k s).val (Fin.last (k+1)) = s.val (Fin.last (k+1)) / 2 := by
  simp [lower, halfSimplex]

lemma upper_init (s : S (k+1)) (i : Fin k) :
    (upper k s).val i.castSucc.castSucc = s.val i.castSucc.castSucc := by
  simp [upper, halfSimplex]

lemma upper_penult (s : S (k+1)) :
    (upper k s).val (Fin.last k).castSucc = s.val (Fin.last k).castSucc / 2 := by
  simp [upper, halfSimplex]

lemma upper_last (s : S (k+1)) :
    (upper k s).val (Fin.last (k+1)) =
      s.val (Fin.last k).castSucc / 2 + s.val (Fin.last (k+1)) := by
  simp [upper, halfSimplex]

end HTFamily.M
