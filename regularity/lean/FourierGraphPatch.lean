import FourierGraphMask
/-!
# One smooth ambient extension with uniform derivative estimates on every sheet
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open AffinePlot Rapid
variable {X Y : Type} {n m k j r : ℕ} {d c ε : ℝ} {A B C : ℕ→ℝ}
  {p : Point n→Actual ι} {g : Point n→Lifts ι}
  {γ : Point m→Ω ι→Point n}

namespace Sheet
open Filter
variable {a b : ι→ℝ} {ρ : ℝ}
  {w : (ι→ℤ)→X} {G : X→Point n→Lifts ι}

def charge (a : ι→ℝ) (h : 0<ρ) (e : ρ≤1/4) (A : ℕ→ℝ) (r : ℕ) :=
  A r + 2^r*price a h e r*(A r+A r)

lemma charge_nn (a : ι→ℝ) (h : 0<ρ) (e : ρ≤1/4) (hc : ∀ r, 0≤A r) (r : ℕ) :
    0 ≤ charge a h e A r := by
  have u := hc r
  have v := price_nn a h e r
  unfold charge;positivity

variable {U : X→ambient n ι→Space ι}

def localPatch (a : ι→ℝ) (ρ : ℝ) (U : X→ambient n ι→Space ι) (i j : X) :=
  fun z => U i z + mask a ρ z.2 • (U j z-U i z)

def patch (a : ι→ℝ) (ρ : ℝ) (U : X→ambient n ι→Space ι) (w : (ι→ℤ)→X) :=
  fun z => localPatch a ρ U (w 0) (w (index a z.2)) z

lemma patch_near (h : 0<ρ) (e : ρ≤1/4) (z : ambient n ι) :
    patch a ρ U w =ᶠ[𝓝 z] localPatch a ρ U (w 0) (w (index a z.2)) := by
  by_cases hz : project z.2 ∈ seam a (ρ/2/2)
  · filter_upwards [continuousAt_snd.eventually (seam_local (half_pos h) hz)] with y hy
    simp only [patch,localPatch,mask_zero h e hy,zero_smul]
  · filter_upwards [continuousAt_snd.eventually (index_local (half_pos (half_pos h)) hz)]
      with y hy
    rw [patch,hy]

lemma local_smooth (a : ι→ℝ) (h : 0<ρ) (e : ρ≤1/4)
    (hf : ∀i, ContDiff ℝ ∞ (U i)) (i j : X) :
    ContDiff ℝ ∞ (localPatch a ρ U i j) :=
  (hf i).add (((mask_smooth a h e).comp contDiff_snd).smul ((hf j).sub (hf i)))

lemma local_size (a : ι→ℝ) (h : 0<ρ) (e : ρ≤1/4) (r : ℕ)
    (hf : ∀i, ContDiff ℝ ∞ (U i)) (hs : ∀i, Size (U i) r (d*A r)) (i j : X) :
    Size (localPatch a ρ U i j) r (d*charge a h e A r) := by
  let L := ContinuousLinearMap.snd ℝ (Param n) (Space ι)
  have hm := (mask_smooth a h e).comp L.contDiff
  have hd : ContDiff ℝ ∞ (U j-U i) := (hf j).sub (hf i)
  have hh : Size (U j-U i) r (d*A r+d*A r) := by
    intro x k hk
    rw [iteratedFDeriv_sub_apply ((hf j).of_le (by simp)).contDiffAt
      ((hf i).of_le (by simp)).contDiffAt]
    exact (norm_sub_le _ _).trans (add_le_add (hs _ x _ hk) (hs _ x _ hk))
  have b := Gauge.scalar_size hm hd (Gauge.pre (L:=L) (ContinuousLinearMap.norm_snd_le ..)
    (mask_smooth a h e) (mask_bound a h e r).choose_spec) hh
  exact Gauge.resize (Gauge.add (hf i) (hm.smul hd) (hs i) b) le_rfl
    (le_of_eq (by unfold charge price;ring))

end Sheet

end HaefligerThurston.Fourier.Graph
