import FiniteSlotCompact

/-!
# Smooth parameter graphs and the compact displacement from a reference

Every graph is barycentric on the parameter simplex, with the same
total mass as its exterior reference at all parameters. At a constant
tuple of input parameters the relative displacement is identically zero.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Rapid Set Metric Filter Topology
open AffinePlot (Point Param domain interpolate mix mix_apply bary)
open scoped ContDiff

variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {m n k : ℕ}

lemma smooth_mix {x : T → Fin (m+1) → E} {t : T → Param m}
    (hx : ∀ i, ContDiff ℝ ∞ (fun z => x z i)) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ (fun z => mix (x z) (t z)) := by
  simp only [mix_apply]
  exact ContDiff.sum (fun i _ => ((contDiff_apply ℝ ℝ i).comp ht).smul (hx i))

structure Graph (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (m k : ℕ) where
  parameter : Param m × E → Param k
  reference : Param m →L[ℝ] Param k
  smooth : ContDiff ℝ ∞ parameter
  outside : ∃ R : ℝ, ∀ t x, R < ‖x‖ → parameter (t,x) = reference t
  total : ∀ t x, ∑ i, parameter (t,x) i = ∑ i, reference t i
  valid : ∀ t : Point m, ∀ x, parameter (t.val,x) ∈ domain k

namespace Graph

variable (G : Graph E m k)

def point (t : Point m) (x : E) : Point k := ⟨_,G.valid t x⟩

lemma continuous : Continuous (Function.uncurry G.point) := by
  apply Continuous.subtype_mk
  exact G.smooth.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    continuous_snd)

def effect (F : Param n → Equiv.Perm E) (v : Fin (k+1) → Param n) (t : Param m) (x : E) :=
  F (mix v (G.reference t)) ((F (mix v (G.parameter (t,x)))).symm x) - x

abbrev Vertices (k n : ℕ) := Fin (k+1) → Param n

variable {F : Param n → Equiv.Perm E}

lemma effect_smooth (h : Global F) :
    ContDiff ℝ ∞ (fun z : Vertices k n × Param m × E => G.effect F z.1 z.2.1 z.2.2) := by
  have hf : ContDiff ℝ ∞ (fun z : Vertices k n × Param m × E =>
      mix z.1 (G.reference z.2.1)) :=
    smooth_mix (fun i => (contDiff_apply ℝ (Param n) i).comp contDiff_fst)
      (G.reference.contDiff.comp contDiff_snd.fst)
  have hg : ContDiff ℝ ∞ (fun z : Vertices k n × Param m × E =>
      mix z.1 (G.parameter z.2)) :=
    smooth_mix (fun i => (contDiff_apply ℝ (Param n) i).comp contDiff_fst)
      (G.smooth.comp contDiff_snd)
  exact (h.smooth.comp (hf.prodMk (h.smooth_inv.comp
    (hg.prodMk contDiff_snd.snd)))).sub contDiff_snd.snd

lemma diagonal (F : Param n → Equiv.Perm E) (p : Param n) (t : Param m) :
    G.effect F (fun _ => p) t = 0 := by
  funext x
  rw [effect,mix_apply,mix_apply,← Finset.sum_smul,← Finset.sum_smul,G.total,
    Equiv.apply_symm_apply,sub_self]
  rfl

lemma effect_out {R : ℝ} (h : ∀ t x, R < ‖x‖ → G.parameter (t,x) = G.reference t)
    (F : Param n → Equiv.Perm E) (v : Vertices k n) (t : Param m) (x : E) (hx : R < ‖x‖) :
    G.effect F v t x = 0 := by
  rw [effect,h t x hx,Equiv.apply_symm_apply,sub_self]

lemma spatial_continuous {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {u : X → T → E → E} (h : ContDiff ℝ ∞ (fun z : X × T × E => u z.1 z.2.1 z.2.2)) :
    Continuous (fun z : X × T × E => fderiv ℝ (u z.1 z.2.1) z.2.2) := by
  let f := fun p : X × T => u p.1 p.2
  have he : ContDiff ℝ ∞ (fun z : (X × T) × E => (z.1.1,z.1.2,z.2)) :=
    contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)
  have hf : ContDiff ℝ ∞ (Function.uncurry f) := h.comp he
  have hd : ContDiff ℝ ∞ (fun z : (X × T) × E => fderiv ℝ (f z.1) z.2) :=
    contDiff_iff_contDiffAt.mpr (fun _ => AffinePlot.spatial_smooth hf.contDiffAt)
  exact hd.continuous.comp ((continuous_fst.prodMk continuous_snd.fst).prodMk continuous_snd.snd)

lemma derivative_continuous (h : Global F) :
    Continuous (fun z : Vertices k n × Param m × E =>
      fderiv ℝ (G.effect F z.1 z.2.1) z.2.2) :=
  spatial_continuous (u:=G.effect F) (G.effect_smooth h)

end Graph
end HaefligerThurston.FiniteSlot
