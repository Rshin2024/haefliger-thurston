import FiniteSlotGraph

/-!
# A uniform graph threshold near the diagonal of vertex parameters

The tube lemma is applied to the compact diagonal, the full parameter
simplex and one spatial ball. Outside the ball the spatial derivative
of the relative displacement vanishes.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Graph
open Rapid Set Filter Topology Metric
open AffinePlot (Param Point domain interpolate mix bary)
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {m k n : ℕ} (G : Graph E m k) {F : Param n → Equiv.Perm E}

def Close (v : Fin (k+1) → Point n) (δ : ℝ) :=
  ∀ i j, dist (v i) (v j) < δ

def allEqual (n k : ℕ) : Set (Vertices k n) :=
  (fun t : Param n => fun _ : Fin (k+1) => t) '' domain n

lemma allEqual_compact (n k : ℕ) : IsCompact (allEqual n k) :=
  (AffinePlot.compact n).image (continuous_pi (fun _ => continuous_id))

lemma in_tube {V : Set (Vertices k n)} (h : IsOpen V) (e : allEqual n k ⊆ V) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Fin (k+1) → Point n, Close v δ → (fun j => (v j).val) ∈ V := by
  obtain ⟨δ,hd,hv⟩ := (allEqual_compact n k).exists_thickening_subset_open h e
  refine ⟨δ,hd,?_⟩
  intro v he
  apply hv
  apply mem_thickening_iff.mpr
  refine ⟨_,⟨(v 0).val,(v 0).property,rfl⟩,?_⟩
  exact (dist_pi_lt_iff hd).mpr (fun i => he i 0)

lemma small (h : Global F) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Fin (k+1) → Point n, Close v δ →
      ∀ t : Point m, ∀ x, ‖fderiv ℝ (G.effect F (fun j => (v j).val) t.val) x‖ ≤ 1/4 := by
  obtain ⟨R,hR⟩ := G.outside
  let S : Set (Vertices k n × Param m × E) :=
    {z | ‖fderiv ℝ (G.effect F z.1 z.2.1) z.2.2‖ < 1/4}
  have hs : IsOpen S := isOpen_lt (G.derivative_continuous h).norm continuous_const
  let K := domain m ×ˢ closedBall (0:E) R
  have hk : IsCompact K := (AffinePlot.compact m).prod (isCompact_closedBall _ _)
  have he : allEqual n k ×ˢ K ⊆ S := by
    rintro ⟨v,t,x⟩ ⟨⟨p,_,rfl⟩,_⟩
    change ‖fderiv ℝ (G.effect F (fun _ => p) t) x‖ < 1/4
    rw [diagonal,fderiv_zero,Pi.zero_apply,norm_zero]
    norm_num
  obtain ⟨U,V,hu,_,h₁,h₂,h₃⟩ := generalized_tube_lemma (allEqual_compact n k) hk hs he
  obtain ⟨δ,hd,he⟩ := in_tube hu h₁
  refine ⟨δ,hd,?_⟩
  intro v hv t x
  by_cases hx : x ∈ closedBall (0:E) R
  · exact (h₃ (show ((fun j => (v j).val),t.val,x) ∈ U ×ˢ V
      from ⟨he v hv,h₂ ⟨t.property,hx⟩⟩)).le
  have hz : G.effect F (fun j => (v j).val) t.val =ᶠ[𝓝 x] 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    exact G.effect_out hR _ _ _ y (lt_of_not_ge (fun hh => hy (mem_closedBall_zero_iff.mpr hh)))
  rw [hz.fderiv_eq,fderiv_zero,Pi.zero_apply,norm_zero]
  norm_num

omit [FiniteDimensional ℝ E] in
lemma varies (h : Global F) (v : Vertices k n) :
    AffinePlot.Varies (fun t : Point m => G.effect F v t.val) := by
  obtain ⟨R,hR⟩ := G.outside
  have hs : ContDiff ℝ ∞ (Function.uncurry (G.effect F v)) :=
    (G.effect_smooth h).comp (contDiff_const.prodMk contDiff_id)
  exact ⟨G.effect F v,R,univ,isOpen_univ,subset_univ _,fun _ => rfl,
    fun t _ => G.effect_out hR _ v t,fun _ _ => hs.contDiffAt⟩


def Fits (x : Plot E k) (u : Point m → Equiv.Perm E) :=
  ∀ t z, (u t).symm z = (x.val (G.point t z)).symm z

def Admissible (x : Plot E k) := ∃ u, Valid u ∧ G.Fits x u

theorem realize (x : Plot E n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Fin (k+1) → Point n, Close v δ → G.Admissible (x.pull v) := by
  obtain ⟨F,hF,e⟩ := x.valid
  obtain ⟨δ,hd,hv⟩ := G.small hF
  refine ⟨δ,hd,?_⟩
  intro v h
  obtain ⟨g,hg,he⟩ := (G.varies hF (fun j => (v j).val)).realize (hv v h)
  let L := (interpolate v).comp G.reference
  let r := fun t : Point m => F (L t.val)
  have hr : Valid r := ⟨_,hF.pre L,fun _ => rfl⟩
  let u := fun t : Point m => (g t).val⁻¹ * r t
  have hu : Valid u := (of_admits hg).inv.mul hr
  let y := x.val (v (Fin.last k))
  refine ⟨fun t => u t*y⁻¹,hu.mul (x.valid.inv.atTime _),?_⟩
  intro t z
  rw [Plot.pull_apply]
  change (u t * y⁻¹).symm z = (x.val (bary v (G.point t z)) * y⁻¹).symm z
  change ((u t * y⁻¹)⁻¹) z = ((x.val (bary v (G.point t z)) * y⁻¹)⁻¹) z
  rw [mul_inv_rev,mul_inv_rev,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply]
  apply congrArg (fun p : E => ((y⁻¹)⁻¹ : Equiv.Perm E) p)
  rw [inv_inv,← e]
  have he' : (g t).val z = r t ((F (bary v (G.point t z)).val).symm z) := by
    rw [show (g t).val z = z + G.effect F (fun j => (v j).val) t.val z from he t z,
      effect,add_sub_cancel]
    rfl
  rw [he']
  exact (r t).symm_apply_apply _

end HaefligerThurston.FiniteSlot.Graph
