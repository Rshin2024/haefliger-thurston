import FiniteDirect.JointSquare

/-!
# Dyadic subdivision of one transport

The triangle for a bisection is the affine pullback born from averaging
the two square coordinates. Its middle face is the uncut input. Both
other faces halve distances in the original parameter.
-/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.JointOne

open Equiv Metric Set Filter Topology
open scoped ContDiff unitInterval
open FiniteDirect Critical Critical.Component.Square

variable {n : ℕ}

def midway (s : Δ 2) : Δ 1 :=
  ⟨(1/2:ℝ) • (proj first s).val + (1/2:ℝ) • (proj second s).val,
    convex_stdSimplex ℝ _ (proj first s).property (proj second s).property
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)⟩

def halfMap (i : Fin 3) (t : Δ 1) : Δ 1 := midway (Component.Square.insert i t)

omit [Regularity] in
theorem midway_time (s : Δ 2) : (time (midway s) : ℝ) =
    1/2 * ((triangle s).1 : ℝ) + 1/2 * ((triangle s).2 : ℝ) := rfl

omit [Regularity] in
theorem half_zero (t : Δ 1) : (time (halfMap 0 t) : ℝ) = 1/2 * (time t:ℝ) + 1/2 := by
  rw [halfMap,midway_time,face0]
  change (1:ℝ)/2 * (time t:ℝ) + 1/2 * 1 = _
  rw [mul_one]

omit [Regularity] in
theorem half_one (t : Δ 1) : halfMap 1 t = t := by
  apply time.injective
  apply Subtype.ext
  rw [halfMap,midway_time,face1]
  change (1:ℝ)/2 * (time t:ℝ) + 1/2 * (time t:ℝ) = _
  ring

omit [Regularity] in
theorem half_two (t : Δ 1) : (time (halfMap 2 t) : ℝ) = 1/2 * (time t:ℝ) := by
  rw [halfMap,midway_time,face2]
  change (1:ℝ)/2 * 0 + 1/2 * (time t:ℝ) = _
  rw [mul_zero,zero_add]

omit [Regularity] in
theorem half_dist (i : Fin 3) (hi : i = 0 ∨ i = 2) (s t : Δ 1) :
    dist (time (halfMap i s)) (time (halfMap i t)) = 1/2 * dist (time s) (time t) := by
  change dist (time (halfMap i s):ℝ) (time (halfMap i t):ℝ) = 1/2 * dist (time s:ℝ) (time t:ℝ)
  rcases hi with rfl | rfl
  · rw [half_zero,half_zero,dist_add_right,Real.dist_eq,← mul_sub,abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),Real.dist_eq]
  · rw [half_two,half_two,Real.dist_eq,← mul_sub,abs_mul,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),Real.dist_eq]

/-- Pull back both transport endpoints along the affine bisection. -/
def bisect (z : Simplex n 1) : Simplex n 2 := by
  refine ⟨fun a b => z.val (midway a) (midway b),?_⟩
  refine ⟨fun a x => z.property.identity _ _,
    fun a b c x => z.property.composition _ _ _ _,?_,?_⟩
  · obtain ⟨R,hR⟩ := z.property.support
    exact ⟨R,fun a b x hx => hR _ _ _ hx⟩
  intro a b x
  obtain ⟨U,hU,F,hF,e⟩ := z.property.smooth (midway a) (midway b) x
  let L : Parameters 2 →L[ℝ] Parameters 1 :=
    (1/2:ℝ) • param first + (1/2:ℝ) • param second
  let P := fun y : Parameters 2 × Parameters 2 × E n => (L y.1,L y.2.1,y.2.2)
  have hP : ContDiff ℝ order P :=
    (L.contDiff.comp contDiff_fst).prodMk
      ((L.contDiff.comp contDiff_snd.fst).prodMk contDiff_snd.snd)
  refine ⟨P ⁻¹' U,hP.continuous.continuousAt.preimage_mem_nhds hU,F ∘ P,
    hF.comp hP.contDiffOn (fun _ hy => hy),?_⟩
  exact fun s t y hy => e (midway s) (midway t) y hy

theorem middle (z : Simplex n 1) : facet (bisect z) 1 = z := by
  apply Subtype.ext
  funext s t
  change z.val (halfMap 1 s) (halfMap 1 t) = _
  rw [half_one,half_one]

theorem split {M : Type*} [AddCommGroup M] {f : Simplex n 1 → M}
    (h : TriangleLaw f) (z : Simplex n 1) :
    f z = f (facet (bisect z) 0) + f (facet (bisect z) 2) := by
  have e : f (facet (bisect z) 0) - f (facet (bisect z) 1) + f (facet (bisect z) 2) = 0 :=
    h (bisect z)
  rw [middle] at e
  exact sub_eq_zero.mp (by rw [← neg_eq_zero,← e]; abel)

end FiniteTransport.JointOne
