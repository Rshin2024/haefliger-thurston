import Peak.QInterface
import Peak.CGroup
import Peak.CEntry

/-! From a common representative to a bound on the scaled distance
between the inverse charts. -/
noncomputable section
namespace Peak.Q
open Metric MeasureTheory Filter
open scoped Topology
variable {d : Shape} {n : ℕ}


def Close (n : ℕ) (B : ℝ) (g h : D d) (W : Weight d) : Prop :=
  ∀ (y : E d) (k : ℕ), k < n → W k (g y) ≠ 0 ∨ W k (h y) ≠ 0 →
    band n k * dist (g y) (h y) ≤ B*(n:ℝ)

lemma band_floor (n k : ℕ) : wh n ^ 10 ≤ band n k := by
  exact le_mul_of_one_le_right (by unfold wh; positivity)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))

lemma band_pos (n k : ℕ) : 0 < band n k := by unfold band wh; positivity

lemma pair_ctrl {g h : Maps d} (hg : uniformD g) (hh : uniformD h) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m, ctrl C (g m) ∧ ctrl C (h m) := by
  obtain ⟨cg, hg, e⟩ := hg
  obtain ⟨ch, _, f⟩ := hh
  refine ⟨max cg ch, le_max_of_le_left hg, fun m => ?_⟩
  have a := le_max_left cg ch
  have b := le_max_right cg ch
  exact ⟨⟨(e m).1.mono a a, (e m).2.mono a a⟩, ⟨(f m).1.mono b b, (f m).2.mono b b⟩⟩

lemma inverse_near {C : ℝ} {s t : D d} (ht : ctrl C t) (hn : 0 < n)
    (k : ℕ) (y : E d)
    (he : band n k * dist (s (s⁻¹ y)) (t (s⁻¹ y)) ≤ 2*((n:ℝ)+1)) :
    band n k * dist (s⁻¹ y) (t⁻¹ y) ≤ 4*(C+1)*(n:ℝ) := by
  have hu := ht.inv.dist_le (t (s⁻¹ y)) (s (s⁻¹ y))
  have hi : s (s⁻¹ y) = y := s.apply_symm_apply y
  rw [show t⁻¹ (t (s⁻¹ y)) = s⁻¹ y from t.symm_apply_apply _, hi, dist_comm (t (s⁻¹ y))] at hu
  rw [hi] at he
  have hC := ht.nonneg
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  calc
    _ ≤ band n k * ((C+1) * dist y (t (s⁻¹ y))) :=
      mul_le_mul_of_nonneg_left hu (band_pos n k).le
    _ = (C+1)*(band n k * dist y (t (s⁻¹ y))) := mul_left_comm _ _ _
    _ ≤ (C+1)*(2*((n:ℝ)+1)) := mul_le_mul_of_nonneg_left he (by positivity)
    _ ≤ _ := by nlinarith

lemma close_of_rep {N : ℕ → ℕ} {G : ∀ m, Grid d (N m)}
    {ι : Type} [Fintype ι] {A : ι → Maps d} {μ : ℝ} (P : Masks A N G μ)
    (l : P.L) (s t : ι) (e : P.rep l s = P.rep l t)
    {m : ℕ} (hn : 0 < N m) {C : ℝ} (hs : ctrl C (A s m)) (ht : ctrl C (A t m)) :
    Close (N m) (4*(C+1)) (A s m)⁻¹ (A t m)⁻¹ (P.w l m) := by
  intro y k _ h
  rcases h with h|h
  · exact inverse_near ht hn k y (P.near l s t m k _ h e)
  · rw [dist_comm]
    exact inverse_near hs hn k y (P.near l t s m k _ h e.symm)

end Peak.Q
