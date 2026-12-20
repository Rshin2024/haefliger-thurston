import FirstOrder.LPath
import Mathlib.Tactic.Linarith

/-!
# Uniform derivative estimates for the conjugation prism

Only the spatial argument is differentiated. The actor and its inverse
are estimated at arbitrary times, so a single cofinite set works for all
pairs of simplex parameters simultaneously.
-/

noncomputable section
namespace HTFirst.Local
open FiniteTransport Filter
open scoped ContDiff Topology

variable {n k : ℕ} {I : Type}

/-- Fixing both simplex parameters in a joint local representative gives
the actual derivative in its full spatial domain. -/
theorem row_spatial (u : Row n k) (a b : Δ k) : ContDiff ℝ 1 (u.val a b) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  obtain ⟨V,hV,G,hG,e⟩ := u.property.smooth a b x
  let F := fun z : E n => (a.val,b.val,z)
  have hF : ContDiff ℝ 1 F := contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)
  have he : u.val a b =ᶠ[𝓝 x] G ∘ F := by
    filter_upwards [hF.continuous.continuousAt.preimage_mem_nhds (x:=x) hV] with y hy
    exact (e a b y hy).symm
  have h : ContDiffAt ℝ 1 G (F x) := hG.contDiffAt hV
  exact (h.comp x hF.contDiffAt).congr_of_eventuallyEq he

/-- Control a two-factor product without any lower bound on the dimension. -/
theorem near_comp {f g : E n → E n} {a b : ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h : Near f a) (k : Near g b) (hb : b ≤ 1) :
    Near (f ∘ g) (2*a+b) := by
  intro x
  let L := fderiv ℝ f (g x)
  let M := fderiv ℝ g x
  let e := ContinuousLinearMap.id ℝ (E n)
  have hu : ‖L-e‖ ≤ a := h (g x)
  have hv : ‖M-e‖ ≤ b := k x
  have he : ‖e‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hm : ‖M‖ ≤ 2 := by
    have hs := norm_add_le (M-e) e
    rw [sub_add_cancel] at hs
    linarith
  rw [fderiv_comp x (hf (g x)) (hg x)]
  change ‖L.comp M - e‖ ≤ _
  have hsplit : L.comp M - e = (L-e).comp M + (M-e) := by
    rw [ContinuousLinearMap.sub_comp,ContinuousLinearMap.id_comp,sub_add_sub_cancel]
  rw [hsplit]
  exact (norm_add_le _ _).trans (add_le_add
    (((L-e).opNorm_comp_le M).trans ((mul_le_mul hu hm (norm_nonneg _) ((norm_nonneg _).trans hu)).trans_eq
      (mul_comm a 2))) hv)

theorem walk_bound (A : Actor n I) (t : Δ k → ℝ) (u : Arr n I k)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in cofinite, ∀ a b, Near (walk A t i (u.val i) a b) ε := by
  let δ : ℝ := min 1 (ε/7)
  have hd : 0 < δ := lt_min zero_lt_one (by linarith)
  have hb : δ ≤ 1 := min_le_left _ _
  filter_upwards [A.small δ hd,u.property δ hd] with i ha hu
  intro a b x
  let F : E n → E n := A.path i (t b)
  let G : E n → E n := (u.val i).val a b
  let H : E n → E n := (A.path i (t a)).symm
  have hs : Differentiable ℝ F :=
    ((A.smooth i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have ht : Differentiable ℝ G :=
    (row_spatial (u.val i) a b).differentiable (by simp)
  have hv : Differentiable ℝ H :=
    ((A.back i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hfg := near_comp hs ht (ha (t b)).1 (hu a b) hb
  have hlast := near_comp (hs.comp ht) hv hfg (ha (t a)).2 hb
  exact (hlast x).trans (by linarith [show δ ≤ ε/7 from min_le_right _ _])

end HTFirst.Local
