import WeightedCERows

/-!
# The total homotopy and the corrected inclusion

The finite geometric series is unrolled recursively.  Its remainder
decreases the supported degree, with the reduced bottom treated separately.
The final theorem combines exact free rows, the signed semidirect-product
differential, the separated-support construction and the cutoff correction.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open ExteriorAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {P B : Submodule ℚ L}
variable {S : Semidirect P B} {h : E L →ₗ[ℚ] E L} {p i n m : ℕ} {z : E L}

/-- h + hR + ... + hR^(m-1), with R = 1 − dh − hd. -/
def series (h : E L →ₗ[ℚ] E L) : ℕ → E L →ₗ[ℚ] E L
  | 0 => 0
  | m+1 => h + series h m ∘ₗ residual d h

namespace Horizontal

variable (H : Horizontal S n h)

include H

lemma remainder (hi : i+(p+1) ≤ n) (hz : z ∈ bi P B i (p+1)) :
    residual d h z = -(S.ver (h z) + h (S.ver z)) := by
  have e := (H p i hi z hz).2
  rw [residual_apply,Semidirect.ver,LinearMap.sub_apply,LinearMap.sub_apply,map_sub]
  conv_lhs => lhs; lhs; rw [← e]
  abel

lemma bottom (hi : i+1 ≤ n) (hz : z ∈ bi P B i 1) : residual d h z = 0 := by
  rw [H.remainder hi hz,S.ver_bottom hz,S.ver_bottom (H 0 i hi z hz).1,map_zero,add_zero,neg_zero]

lemma lower (hi : i+(p+2) ≤ n) (hz : z ∈ bi P B i (p+2)) :
    residual d h z ∈ bi P B (i+1) (p+1) := by
  rw [H.remainder hi hz]
  exact Submodule.neg_mem _ (Submodule.add_mem _
    (S.ver_mem (H (p+1) i hi z hz).1) (H p i (by omega) _ (S.ver_mem hz)).1)

theorem series_identity (hi : i+(p+1) ≤ n) (hm : p < m) (hz : z ∈ bi P B i (p+1)) :
    d (series h m z) + series h m (d z) = z := by
  rw [← residual_zero_iff]
  induction m generalizing p i z with
  | zero => omega
  | succ m ih =>
    rw [series,residual_comp d _ _ d_sq]
    cases p with
    | zero => rw [H.bottom hi hz,map_zero]
    | succ p => exact ih (i := i+1) (p := p) (by omega) (by omega) (H.lower hi hz)

lemma series_support (m : ℕ) (hi : i+(p+1) ≤ n) (hz : z ∈ bi P B i (p+1)) :
    series h m z ∈ marked B (i+(p+1)) := by
  induction m generalizing p i z with
  | zero => rw [series,LinearMap.zero_apply]; exact Submodule.zero_mem _
  | succ m ih =>
    rw [series,LinearMap.add_apply,LinearMap.comp_apply]
    apply Submodule.add_mem
    · rw [show i+(p+1)=i+1+p by omega]
      exact bi_marked (H p i hi z hz).1
    · cases p with
      | zero => rw [H.bottom hi hz,map_zero]; exact Submodule.zero_mem _
      | succ p =>
        rw [show i+(p+1+1)=i+1+(p+1) by omega]
        exact ih (i := i+1) (p := p) (by omega) (H.lower hi hz)

end Horizontal

theorem Semidirect.total_of_rows (S : Semidirect P B) (rows : ∀ p < n, Realized S (p+1) n) :
    ∃ U : E L →ₗ[ℚ] E L, ∀ p < n, ∀ z ∈ W B (p+1),
      d (U z) + U (d z) = z ∧ U z ∈ marked B (p+1) := by
  obtain ⟨h,H⟩ := S.horizontal_of_rows rows
  refine ⟨series h n,?_⟩
  intro p hp z hz
  have a : z ∈ bi P B 0 (p+1) := by rwa [bi_zero]
  refine ⟨H.series_identity (by omega) hp a,?_⟩
  simpa only [Nat.zero_add] using H.series_support n (by omega) a

variable {M : Type} [LieRing M] [LieAlgebra ℚ M] {I O : Submodule ℚ M}

lemma marked_degree (hz : z ∈ marked B p) : z ∈ W ⊤ (p+1) := by
  refine mark_induction hz ?_ ?_
  · intro _ _ _ hv; exact cons_mem Submodule.mem_top hv
  · intro _ _ ha hb; exact Submodule.add_mem _ ha hb

/-- The source is the ordinary field summand B of the semidirect product.
The target M is the larger supported algebra. -/
theorem corrected_inclusion (S : Semidirect P B)
    (rows : ∀ p < n+1, Realized S (p+1) (n+1))
    (f : L →ₗ[ℚ] M) (hO : ∀ x y, err f x y ∈ O)
    (hB : ∀ x ∈ B, ∀ y, err f x y = 0) (hI : ∀ x ∈ B, f x ∈ I)
    (so : Stable O) (steps : Ladder O n I (n+1)) :
    ∃ H : E L →ₗ[ℚ] E M, ∀ p < n+1, ∀ z ∈ W B (p+1),
      d (H z) + H (d z) = ExteriorAlgebra.map f z ∧ H z ∈ W ⊤ (p+2) := by
  obtain ⟨U,hU⟩ := S.total_of_rows rows
  obtain ⟨J,hJ⟩ := steps.contract so
  refine ⟨corrected f J ∘ₗ U,?_⟩
  intro p hp z hz
  obtain ⟨e,m⟩ := hU p hp z hz
  have aux (w : E M) (hw : w ∈ filt I O (p+1) (p+1)) :=
    hJ (p+1) hp w (filt_mono hp hw)
  constructor
  · rw [LinearMap.comp_apply,LinearMap.comp_apply,
       corrected_chain f J hO hB hI (fun w hw => (aux w hw).1) m,← map_add,e,
       corrected_inner f J hB hz]
  · change ExteriorAlgebra.map f (U z) - J (defect f (U z)) ∈ W ⊤ (p+2)
    exact Submodule.sub_mem _ (map_mem f (fun _ _ => Submodule.mem_top) (marked_degree m))
      (aux _ (defect_separated f hO hB hI m)).2

end
end HaefligerThurston.WeightedCE
