import PrefixTorusFlow
/-!
# Stability and a quadratic difference estimate for the negative flow

The residual of the displacement after removing the term -F is small
Lipschitz on a bounded finite-band ball. The comparison uses a first
derivative only on the field difference, never on an actual error.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Torus
open MeasureTheory Smooth Evaluation Phase Metric Set Filter
open scoped Topology ContDiff NNReal
variable {ι : Type} [Fintype ι] {F G H : Field ι} {δ ε B L D : ℝ}

def Near (δ : ℝ) (F G : Field ι) := ∀ x, ‖F x - G x‖ ≤ δ
def Small (δ : ℝ) (F : Field ι) := ∀ x, ‖F x‖ ≤ δ
def Lip (L : ℝ) (F : Field ι) := ∀ x y, ‖F x - F y‖ ≤ L * ‖x-y‖

lemma Near.nn (h : Near δ F G) : 0 ≤ δ := (norm_nonneg _).trans (h 0)

lemma Near.symm (h : Near δ F G) : Near δ G F :=
  fun x => by rw [norm_sub_rev];exact h x

lemma Near.mono (h : Near δ F G) (e : δ ≤ ε) : Near ε F G := fun x => (h x).trans e

lemma Near.trans (h : Near δ F G) (k : Near ε G H) : Near (δ+ε) F H :=
  fun x => (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (h x) (k x))

lemma Near.small (h : Near δ F G) : Small δ (F-G) := h

lemma Small.nn (h : Small δ F) : 0 ≤ δ := (norm_nonneg _).trans (h 0)
lemma Small.mono (h : Small δ F) (e : δ ≤ ε) : Small ε F := fun x => (h x).trans e

lemma Lip.mono (h : Lip L F) (e : L ≤ D) : Lip D F :=
  fun x y => (h x y).trans (mul_le_mul_of_nonneg_right e (norm_nonneg _))

lemma span_bound {u d : ℝ → Space ι} (hd : ∀ s, HasDerivAt u (d s) s)
    (hb : ∀ s ∈ Icc (0:ℝ) 1, ‖d s‖ ≤ B)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : ‖u s - u 0‖ ≤ B := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have e := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hd t).hasDerivWithinAt) hb h₀ hs
  rw [Real.norm_eq_abs,sub_zero,abs_of_nonneg hs.1] at e
  exact e.trans (mul_le_of_le_one_right ((norm_nonneg _).trans (hb 0 h₀)) hs.2)

namespace Regular
variable (h : Regular F) (g : Regular G)

include h in
lemma distance (hb : Small B F) (x : Space ι) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ‖wind F s x - x‖ ≤ B := by
  have e := span_bound (fun t => h.velocity t x) (fun t _ => by
    rw [norm_neg];exact hb _) hs
  rwa [h.initial] at e

include h in
lemma moves (hb : Small B F) : Near B (omega F) id :=
  fun x => h.distance hb x ⟨zero_le_one,le_rfl⟩

include h g in
lemma stable (hL : Lip (1/2) G) (he : Near δ F G) (x : Space ι)
    {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    ‖wind F s x - wind G s x‖ ≤ 2*δ := by
  let u := fun t => wind F t x - wind G t x
  have hd (t) : HasDerivAt u (-F (wind F t x) - -G (wind G t x)) t :=
    (h.velocity t x).sub (g.velocity t x)
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) hc.norm.continuousOn
  have hb (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) :
      ‖-F (wind F a x) - -G (wind G a x)‖ ≤ δ + (1/2)*‖u t‖ := by
    rw [neg_sub_neg,norm_sub_rev]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (G (wind F a x)) _).trans
    exact add_le_add (he _) ((hL _ _).trans
      (mul_le_mul_of_nonneg_left (hm ha) (by norm_num)))
  have hw := span_bound hd hb ht
  have h₀ : u 0 = 0 := by simp [u,h.initial,g.initial]
  rw [h₀,sub_zero] at hw
  exact (hm hs).trans (by change ‖u t‖ ≤ _;linarith)

include h g in
lemma stable_one (hL : Lip (1/2) G) (he : Near δ F G) : Near (2*δ) (omega F) (omega G) :=
  fun x => h.stable g hL he x ⟨zero_le_one,le_rfl⟩

include h g in
lemma defect (he : Near δ F G) (hb : Small B F)
    (hl : Lip D (F-G)) (hD : 0 ≤ D)
    (hk : Lip L G) (hL : 0 ≤ L) (hs : L ≤ 1/2) :
    Small (D*B + L*(2*δ)) ((omega F-omega G)+(F-G)) := by
  intro x
  let u := fun t => wind F t x - wind G t x + t • (F x - G x)
  let d := fun t => -F (wind F t x) - -G (wind G t x) + (F x - G x)
  have hd (t) : HasDerivAt u (d t) t := by
    have e := (hasDerivAt_id' t).smul_const (F x - G x)
    rw [one_smul] at e
    exact ((h.velocity t x).sub (g.velocity t x)).add e
  have hd' (t) (ht : t ∈ Icc (0:ℝ) 1) : ‖d t‖ ≤ D*B + L*(2*δ) := by
    have eq : d t = ((F-G) x - (F-G) (wind F t x)) +
        (G (wind G t x) - G (wind F t x)) := by simp only [Pi.sub_apply,d];abel
    rw [eq]
    apply (norm_add_le _ _).trans
    rw [norm_sub_rev ((F-G) x),norm_sub_rev (G (wind G t x))]
    exact add_le_add ((hl _ _).trans (mul_le_mul_of_nonneg_left (h.distance hb x ht) hD))
      ((hk _ _).trans (mul_le_mul_of_nonneg_left (h.stable g (hk.mono hs) he x ht) hL))
  have e := span_bound hd hd' (show (1:ℝ) ∈ Icc (0:ℝ) 1 from ⟨zero_le_one,le_rfl⟩)
  simpa only [Pi.add_apply,Pi.sub_apply,omega,u,one_smul,h.initial,g.initial,sub_self,zero_smul,add_zero,sub_zero] using e

end Regular
end HaefligerThurston.Prefix.Torus
