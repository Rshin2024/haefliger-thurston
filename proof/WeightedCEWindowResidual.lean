import WeightedCEFamily

/-!
# Successive residuals preserve the precision budget

If the first correction changes lower bound a to b and the next changes
b to c, the sum of homotopies composed with previous residuals changes a
to c, at every width. This is the interval version of choosing scales
backwards.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open Grading ExteriorAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {G : Grading L}
  {a b c : ℤ} {n k : ℕ} {H F : E L →ₗ[ℚ] E L} {z : E L}
  {I J : Submodule ℚ L}

def thenCorrect (H F : E L →ₗ[ℚ] E L) := H + F ∘ₗ residual d H

lemma thenCorrect_one (h : H 1 = 0) (f : F 1 = 0) : thenCorrect H F 1 = 0 := by
  rw [thenCorrect,LinearMap.add_apply,LinearMap.comp_apply,residual_apply,h,d_one,map_zero,
    map_zero,sub_zero,sub_zero,f,add_zero]

lemma thenCorrect_identity (z : E L) (h : d (F (residual d H z)) + F (d (residual d H z)) =
    residual d H z) : d (thenCorrect H F z) + thenCorrect H F (d z) = z := by
  rw [← residual_zero_iff,thenCorrect,residual_comp d H F d_sq,residual_zero_iff]
  exact h

/-- Support and homogeneous degree, including degree zero. -/
def Moves (I J : Submodule ℚ L) (n : ℕ) (H : E L →ₗ[ℚ] E L) :=
  ∀ k ≤ n, ∀ z ∈ W I k, H z ∈ W J (k+1)

lemma move_residual (h : Moves I J n H) (sub : I ≤ J) (si : Stable I) (sj : Stable J)
    (hk : k ≤ n) (hz : z ∈ W I k) : residual d H z ∈ W J k := by
  rw [residual_apply]
  refine Submodule.sub_mem _ (Submodule.sub_mem _ (W_mono sub hz)
    (d_mem sj (h _ hk _ hz))) ?_
  cases k with
  | zero => rw [d_zero_mem hz,map_zero]; exact Submodule.zero_mem _
  | succ k => exact h _ (by omega) _ (d_mem si hz)

lemma move_correct (h : Moves I J n H) (f : Moves J J n F)
    (sub : I ≤ J) (si : Stable I) (sj : Stable J) : Moves I J n (thenCorrect H F) := by
  intro k hk z hz
  exact Submodule.add_mem _ (h _ hk _ hz) (f _ hk _ (move_residual h sub si sj hk hz))

namespace Grading.Window
variable (h : Window G a b n H) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : b ≤ a)

include h ha hb hab

lemma residual_maps (hk : k ≤ n) (hz : z ∈ W (G.lower a) k) :
    residual d H z ∈ W (G.lower b) k := by
  rw [residual_apply]
  refine Submodule.sub_mem _ (Submodule.sub_mem _ (W_mono (lower_mono hab) hz) ?_) ?_
  · have q := pos_lower (d_pos (by omega : 0 ≤ b) (lower_pos (h.maps _ hk _ hz)))
    rwa [Nat.add_sub_cancel] at q
  · cases k with
    | zero => rw [d_zero_mem hz,map_zero]; exact Submodule.zero_mem _
    | succ k =>
      have q := pos_lower (d_pos ha (lower_pos hz))
      rw [Nat.add_sub_cancel] at q
      exact h.maps k (by omega) _ q

lemma residual_desc (hk : k ≤ n) (hz : z ∈ W (G.lower a) k) (w : ℤ) :
    G.cut (b+w) (residual d H (G.cut (a+w) z)) = G.cut (b+w) (residual d H z) := by
  have hd : G.cut (b+w) (d (H (G.cut (a+w) z))) = G.cut (b+w) (d (H z)) := by
    rw [← cut_d (b+w) hb (lower_pos (h.maps _ hk _ (cut_lower (a+w) hz))),
       h.desc _ hk _ hz w,cut_d (b+w) hb (lower_pos (h.maps _ hk _ hz))]
  rw [residual_apply,residual_apply,map_sub,map_sub,map_sub,map_sub,hd,
    cut_comp (by omega : b+w ≤ a+w) (lower_pos hz)]
  cases k with
  | zero => rw [d_zero_mem hz,d_zero_mem (cut_lower _ hz)]
  | succ k =>
    have e := pos_lower (d_pos ha (lower_pos hz))
    have f := pos_lower (d_pos ha (cut_pos (a+w) (lower_pos hz)))
    rw [Nat.add_sub_cancel] at e f
    rw [← h.desc k (by omega) _ f w,cut_d (a+w) ha (lower_pos hz),h.desc k (by omega) _ e w]

lemma correct (f : Window G b c n F) (hbc : c ≤ b) : Window G a c n (thenCorrect H F) := by
  refine (h.target hbc).add ?_
  constructor
  · intro k hk z hz; exact f.maps k hk _ (h.residual_maps ha hb hab hk hz)
  · intro k hk z hz w
    rw [LinearMap.comp_apply,LinearMap.comp_apply,
      ← f.desc k hk _ (h.residual_maps ha hb hab hk (cut_lower (a+w) hz)) w,
      h.residual_desc ha hb hab hk hz w,f.desc k hk _ (h.residual_maps ha hb hab hk hz)]

omit ha hb hab in
lemma promote : Window G a b (n+1) (overwrite (n+1) H 0) := by
  refine h.extend ?_ ?_
  · intro _ _; exact Submodule.zero_mem _
  · intros; simp

end Grading.Window
end
end HaefligerThurston.WeightedCE
