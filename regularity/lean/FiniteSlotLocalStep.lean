import FiniteSlotRooms
import PlaceCompress

/-!
# Small compact isotopies with prescribed spatial support
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Rapid Shifts ThinArray Set Metric Real
open AffinePlot (applyFamily inverse_smooth)
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {V : Set E} {g : Diff E}

def Local (V : Set E) (g : Diff E) :=
  ∃ p r, Isotopy g p r ∧ ∃ K : Set E, IsCompact K ∧ K ⊆ V ∧ ∀ t, ∀ z ∉ K, p t • z = z

namespace Local

lemma pow_same (m : ℕ) {z : E} (h : g • z = z) : g^m • z = z := by
  induction m with
  | zero => rw [pow_zero,one_smul]
  | succ m ih => rw [pow_succ,mul_smul,h,ih]

lemma power (h : Local V g) (m : ℕ) : Local V (g^m) := by
  obtain ⟨p,r,hi,K,hk,e,hg⟩ := h
  exact ⟨_,_,hi.pow m,K,hk,e,fun t z hz => pow_same _ (hg t z hz)⟩

lemma fixed (h : Local V g) (z : E) (hz : z ∉ V) : g • z = z := by
  obtain ⟨p,r,hi,K,_,e,hg⟩ := h
  rw [← hi.finish 1 le_rfl]
  exact hg _ _ (fun he => hz (e he))

lemma maps (h : Local V g) : Set.MapsTo (Rapid.act g) V V := by
  intro z hz
  by_contra he
  have e : Rapid.act g z = z := g.val.injective (h.fixed _ he)
  exact he (e.symm ▸ hz)

lemma step [FiniteDimensional ℝ E] {u : E → E} (hu : ContDiff ℝ ∞ u)
    {K : Set E} (hk : IsCompact K) (e : K ⊆ V) (ho : ∀ x ∉ K, u x = 0) :
    ∃ (δ : ℝ) (g : Diff E), 0 < δ ∧ δ < 1 ∧ Local V g ∧ ∀ z, g • z = z + δ • u z := by
  have hs : HasCompactSupport u := HasCompactSupport.intro hk ho
  obtain ⟨C,hC,h⟩ := compact_size hu hs 1
  let δ := (1/2:ℝ)/(C+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ < 1 := (div_lt_one (by positivity : 0 < C+1)).mpr (by linarith)
  obtain ⟨R,hR⟩ := hs.isCompact.isBounded.subset_closedBall (0:E)
  let c := fun t => smoothTransition t * δ
  have hc (t : ℝ) : 0 ≤ c t := mul_nonneg (smoothTransition.nonneg _) hδ.le
  have he (t : ℝ) (z : E) : ‖fderiv ℝ (c t • u) z‖ ≤ 1/2 := by
    rw [fderiv_const_smul (hu.differentiable (by simp) _),norm_smul,Real.norm_of_nonneg (hc t)]
    have h₁ : ‖fderiv ℝ u z‖ ≤ C := by simpa only [norm_iteratedFDeriv_one] using h z 1 le_rfl
    apply (mul_le_mul (mul_le_of_le_one_left hδ.le (smoothTransition.le_one t))
      (h₁.trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _) hδ.le).trans_eq
    exact div_mul_cancel₀ _ (by positivity : C+1 ≠ 0)
  have hs₁ (t : ℝ) (z : E) (hz : R < ‖z‖) : c t • u z = 0 := by
    have he : u z = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hz.not_ge (mem_closedBall_zero_iff.mp (hR h)))
    rw [he,smul_zero]
  choose p hp hq using fun t => AffinePlot.single_shift (contDiff_const.smul hu) (hs₁ t) (he t)
  have hf : ContDiff ℝ ∞ (applyFamily p) := by
    have e : applyFamily p = fun z : ℝ × E => z.2 + c z.1 • u z.2 := funext fun z => hq _ _
    rw [e]
    exact contDiff_snd.add (((smoothTransition.contDiff.comp contDiff_fst).mul
      contDiff_const).smul (hu.comp contDiff_snd))
  refine ⟨δ,p 1,hδ,hd,⟨p,R,⟨?_,?_,hp,hf,?_⟩,K,hk,e,?_⟩,?_⟩
  · intro t ht
    apply FaithfulSMul.eq_of_smul_eq_smul (α:=E)
    intro z
    simp [hq,smoothTransition.zero_of_nonpos ht]
  · intro t ht
    apply FaithfulSMul.eq_of_smul_eq_smul (α:=E)
    intro z
    simp only [hq,smoothTransition.one_of_one_le ht,smoothTransition.one]
  · rw [contDiff_iff_contDiffAt]
    exact fun q => inverse_smooth (q:=q) (F:=p) hf.contDiffAt
  · intro t z hz
    rw [hq]
    change z + c t • u z = z
    rw [ho z hz,smul_zero,add_zero]
  · intro z
    simp [hq,smoothTransition.one]

end Local
end HaefligerThurston.FiniteSlot
