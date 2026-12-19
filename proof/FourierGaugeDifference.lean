import FourierGaugeChain
/-!
# Linear variation under composition at every fixed derivative order
-/
noncomputable section
namespace HaefligerThurston.Fourier.Gauge
open Rapid
open scoped Topology ContDiff NNReal

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n m k r j : ℕ} {a b c d C : ℝ} {f : E → F} {x y : E → E}

theorem difference (hf : ContDiff ℝ ∞ f) (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (hb : 1≤b) (v : Size f (n+1) a)
    (px : Size (fderiv ℝ x) n b) (py : Size (fderiv ℝ y) n b) (d : Size (x-y) n c) :
    Size (f ∘ x - f ∘ y) n (variation a b n*c) := by
  have ha := (v 0).nonneg
  have hc := (d 0).nonneg
  have hB := zero_le_one.trans hb
  induction n generalizing F with
  | zero =>
    intro z i hi
    rw [show i=0 by omega,norm_iteratedFDeriv_zero]
    exact value hf v d z
  | succ n ih =>
    have f' := hf.fderiv_right (m:=∞) (by simp)
    have x' := hx.fderiv_right (m:=∞) (by simp)
    have v' : Size (fderiv ℝ f) (n+1) a := fun z => (v z).next
    have d' : Size (fderiv ℝ (x-y)) n c := fun z => (d z).next
    have px' : Size (fderiv ℝ x) n b := fun z => (px z).mono (Nat.le_succ _) le_rfl
    have py' : Size (fderiv ℝ y) n b := fun z => (py z).mono (Nat.le_succ _) le_rfl
    have e := ih f' v' px' py' (d.mono (Nat.le_succ _) le_rfl)
    have t := compose f' hy hb (fun z => (v' z).mono (Nat.le_succ _) le_rfl) py'
    have l := bilinear ((f'.comp hx).sub (f'.comp hy)) x' e px'
    have r := (hx.sub hy).fderiv_right (m:=∞) (by simp)
    have h := bilinear (f'.comp hy) r t d'
    have h₀ := (ha.trans (variation_le ha hB n))
    intro z i hi
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      exact (value hf v d z).trans (mul_le_mul_of_nonneg_right (variation_le ha hB _) hc)
    | succ j =>
      rw [←norm_iteratedFDeriv_fderiv,difference_def hf hx hy]
      apply (At.add (((f'.comp hx).sub (f'.comp hy)).clm_comp x') ((f'.comp hy).clm_comp r)
        (l z) (h z) j (Nat.le_of_succ_le_succ hi)).trans
      rw [variation]
      linarith [mul_nonneg h₀ hc]

lemma shift_bound (hx : ContDiff ℝ ∞ x) (px : Size x (n+1) b) :
    Size (fderiv ℝ (x+id)) n (b+1) := by
  intro z i hi
  rw [norm_iteratedFDeriv_fderiv,iteratedFDeriv_add (hx.of_le (by simp))
    contDiff_id,Pi.add_apply]
  exact (norm_add_le _ _).trans
    (add_le_add (px z _ (Nat.succ_le_succ hi)) (id_bound _ (Nat.succ_pos _) _))

lemma add {g : E → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (v : Size f n a) (w : Size g n b) : Size (f+g) n (a+b) :=
  fun z => At.add hf hg (v z) (w z)

lemma pre {L : G →L[ℝ] E} (hl : ‖L‖≤1) (hf : ContDiff ℝ ∞ f)
    (h : Size f n a) : Size (f ∘ L) n a := by
  intro x i hi
  rw [L.iteratedFDeriv_comp_right hf x (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hl)).trans (h _ _ hi)

lemma post {L : F →L[ℝ] G} (hl : ‖L‖≤1) (hf : ContDiff ℝ ∞ f)
    (h : Size f n a) : Size (L ∘ f) n a := by
  intro x i hi
  exact (L.norm_iteratedFDeriv_comp_left hf.contDiffAt (by simp)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hl).trans (h _ i hi))

end HaefligerThurston.Fourier.Gauge
