import PlaceApplication
import PlaceBundle
import AffinePlotMotion

/-!
# Restoring finitely many smooth slots

The ordinary smoothness condition in an exceptional slot is sufficient.
Its chart is globally invertible, and the entire finite correction
is a finite product of its transported plots.
-/

noncomputable section
namespace HaefligerThurston.Placement
open Rapid AffinePlot Set Filter Metric
open scoped ContDiff

variable {I S D P E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {K : ℝ} {B : Plan I S}

lemma admissible_linear {p : Point n → Diff E} (h : Admits p) (e : E ≃L[ℝ] F) :
    Admits (fun t => linearChange e (p t)) := by
  obtain ⟨g,⟨R,U,ho,hs,hk,hg⟩,he⟩ := h
  refine ⟨linearChange e ∘ g,⟨‖e.toContinuousLinearMap‖*R,U,ho,hs,
    fun t ht => linear_inside e _ (hk _ ht) (linear_region e R),?_⟩,
      fun t => congrArg (linearChange e) (he t)⟩
  intro z hz
  have hc : ContDiff ℝ ∞ (fun q : Param n × F => (q.1,e.symm q.2)) :=
    contDiff_fst.prodMk (e.symm.contDiff.comp contDiff_snd)
  have h₀ := (hg (z.1,e.symm z.2) hz).comp z hc.contDiffAt
  exact e.contDiff.contDiffAt.comp z h₀

lemma admissible_conjugate {p : Point n → Diff E} (h : Admits p) (g : Diff E) :
    Admits (fun t => g * p t * g⁻¹) :=
  (Stairs.admits_product (Admits.constant g) h).right _

namespace Plan

lemma split_select (x : B.source D P K) (U : Set I) :
    B.select x U * B.select x Uᶜ = x := by
  apply Subtype.ext
  funext i
  change ThinArray.cut U x.val i * ThinArray.cut Uᶜ x.val i = _
  by_cases h : i ∈ U
  · rw [ThinArray.cut_mem _ h,ThinArray.cut_out _ (show i ∉ Uᶜ from fun e => e h),mul_one]
  · rw [ThinArray.cut_out _ h,ThinArray.cut_mem _ (show i ∈ Uᶜ from h),one_mul]

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

lemma gather_row (hK : 1 ≤ K) {x y : B.source D P K} (o : S)
    (h : ∀ i, B.owner i = o → x.val i = y.val i) : B.gather hK x o = B.gather hK y o := by
  apply pack_eq_at (B.collection hK x).2 (B.collection hK y).2
  intro i hi
  rw [image,image,h _ hi]

lemma admissible_image (p : Point n → B.source D P K)
    (h : ∀ i, Admits (fun t => (p t).val i)) (i : I) : Admits (fun t => B.image K (p t).val i) :=
  admissible_linear (admissible_conjugate
    (admissible_linear (h i) (scaling D P (-B.D (B.owner i))))
    (mover _ K (B.delta i))) (scaling D P (-B.L (B.owner i)))

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] in
lemma admissible_selection (p : Point n → B.source D P K)
    (h : ∀ i, Admits (fun t => (p t).val i)) (U : Set I) (i : I) :
    Admits (fun t => (B.select (p t) U).val i) := by
  change Admits (fun t => ThinArray.cut U (p t).val i)
  by_cases hi : i ∈ U
  · simp only [ThinArray.cut_mem _ hi]
    exact h i
  · simp only [ThinArray.cut_out _ hi]
    exact Admits.constant _

lemma admissible_lone (hK : 1 ≤ K) (p : Point n → B.source D P K)
    (h : ∀ i, Admits (fun t => (p t).val i)) (i : I) (o : S) :
    Admits (fun t => B.gather hK (B.select (p t) {i}) o) := by
  by_cases e : B.owner i = o
  · subst o
    have he (t) : B.gather hK (B.select (p t) {i}) (B.owner i) =
        B.image K (B.select (p t) {i}).val i :=
      lone hK _ i (fun j _ hj => ThinArray.cut_out (p t).val (s:={i}) hj)
    simp_rw [he]
    exact admissible_image _ (admissible_selection p h {i}) i
  · have he (t) : B.gather hK (B.select (p t) {i}) o = 1 := by
      have hs (j) (hj : B.owner j = o) : (B.select (p t) {i}).val j =
          (1:B.source D P K).val j :=
        ThinArray.cut_out (p t).val (show j ∉ ({i}:Set I) from fun h =>
          e ((Set.mem_singleton_iff.mp h) ▸ hj))
      rw [gather_row hK o hs,map_one]
      rfl
    simp_rw [he]
    exact Admits.constant _

lemma admissible_finite (hK : 1 ≤ K) (U : Set I) (hu : U.Finite)
    (p : Point n → B.source D P K) (h : ∀ i, Admits (fun t => (p t).val i))
    (hs : ∀ i ∉ U, ∀ t, (p t).val i = 1) (o : S) :
    Admits (fun t => B.gather hK (p t) o) := by
  induction U, hu using Set.Finite.induction_on generalizing p with
  | empty =>
    have he (t) : p t = 1 := Subtype.ext (funext fun i => hs i (by simp) t)
    simp only [he,map_one,Pi.one_apply]
    exact Admits.constant _
  | @insert i U hi _ ih =>
    let q := fun t => B.select (p t) ({i}:Set I)ᶜ
    have hq (j) (hj : j ∉ U) (t) : (q t).val j = 1 := by
      change ThinArray.cut _ _ _ = 1
      by_cases e : j = i
      · subst j
        exact ThinArray.cut_out _ (by simp)
      · rw [ThinArray.cut_mem _ (show j ∈ ({i}:Set I)ᶜ from e)]
        exact hs _ (by simp [e,hj]) _
    have he (t) : B.gather hK (p t) o =
        B.gather hK (B.select (p t) {i}) o * B.gather hK (q t) o := by
      rw [← Pi.mul_apply,← map_mul,show B.select (p t) {i} * q t = p t from split_select _ _]
    simp_rw [he]
    exact Stairs.admits_product (admissible_lone hK p h i o)
      (ih q (admissible_selection p h _) hq)

end Plan
end HaefligerThurston.Placement
