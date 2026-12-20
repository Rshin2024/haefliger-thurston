import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
# C¹ gluing over disjoint closed supports

Use the directed set of all finite subsets. At each point the error of any
finite sum is either zero or one omitted summand, and the same statement
holds for the derivatives. No countability or absolute summability estimate
over the whole index set is required.
-/
noncomputable section
namespace HTFirst.Local

open Filter
open scoped Topology ContDiff

section Values
variable {T X Y : Type} [NormedAddCommGroup Y]

/-- Pointwise sum of the family. -/
def glue (f : T → X → Y) (x : X) : Y := ∑' i, f i x

theorem glue_on (f : T → X → Y) (S : T → Set X)
    (disj : Pairwise (fun i j => Disjoint (S i) (S j)))
    (off : ∀ i x, x ∉ S i → f i x = 0) {i : T} {x : X} (hx : x ∈ S i) :
    glue f x = f i x :=
  tsum_eq_single i fun j hji => off j x (Set.disjoint_left.mp (disj hji.symm) hx)

theorem glue_off (f : T → X → Y) (S : T → Set X)
    (off : ∀ i x, x ∉ S i → f i x = 0) {x : X} (hx : ∀ i, x ∉ S i) :
    glue f x = 0 := by
  have he (i : T) := off i x (hx i)
  simp only [glue, he, tsum_zero]

theorem glue_uniformly (f : T → X → Y) (S : T → Set X)
    (disj : Pairwise (fun i j => Disjoint (S i) (S j)))
    (off : ∀ i x, x ∉ S i → f i x = 0)
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, ∀ x, ‖f i x‖ ≤ ε) :
    TendstoUniformly (fun s : Finset T => fun x => ∑ i ∈ s, f i x) (glue f) atTop := by
  classical
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hfin := eventually_cofinite.mp (small (ε/2) (half_pos hε))
  filter_upwards [eventually_ge_atTop hfin.toFinset] with s hs
  intro x
  by_cases h : ∃ i, x ∈ S i
  · obtain ⟨i, hi⟩ := h
    rw [glue_on f S disj off hi]
    have hzero (j : T) (hji : j ≠ i) : f j x = 0 :=
      off j x (Set.disjoint_left.mp (disj hji.symm) hi)
    by_cases hin : i ∈ s
    · rw [Finset.sum_eq_single i (fun j _ hj => hzero j hj) (fun he => (he hin).elim), dist_self]
      exact hε
    · have hi' : ∀ y, ‖f i y‖ ≤ ε/2 :=
        by_contra fun he => hin (hs (hfin.mem_toFinset.mpr he))
      rw [Finset.sum_eq_zero (fun j hj => hzero j (fun hji => hin (hji ▸ hj))),
        dist_zero_right]
      exact (hi' x).trans_lt (half_lt_self hε)
  · have hx : ∀ i, x ∉ S i := fun i hi => h ⟨i,hi⟩
    rw [glue_off f S off hx, Finset.sum_eq_zero (fun i _ => off i x (hx i)), dist_self]
    exact hε

end Values

section FirstDerivative

variable {T X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem fderiv_off (f : T → X → Y) (S : T → Set X) (closed : ∀ i, IsClosed (S i))
    (off : ∀ i x, x ∉ S i → f i x = 0) (i : T) (x : X) (hx : x ∉ S i) :
    fderiv ℝ (f i) x = 0 := by
  have h : f i =ᶠ[𝓝 x] fun _ => (0 : Y) :=
    ((closed i).isOpen_compl.eventually_mem hx).mono fun y hy => off i y hy
  exact h.fderiv_eq.trans (fderiv_const_apply _)

/-- The derivative at a point outside all supports is zero, even if every
neighborhood meets infinitely many supports. -/
theorem gluing [CompleteSpace Y] (f : T → X → Y) (S : T → Set X)
    (closed : ∀ i, IsClosed (S i))
    (disj : Pairwise (fun i j => Disjoint (S i) (S j)))
    (hf : ∀ i, ContDiff ℝ 1 (f i))
    (off : ∀ i x, x ∉ S i → f i x = 0)
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite,
      ∀ x, ‖f i x‖ ≤ ε ∧ ‖fderiv ℝ (f i) x‖ ≤ ε) :
    ContDiff ℝ 1 (glue f) ∧
    (∀ i x, x ∈ S i → glue f x = f i x ∧ fderiv ℝ (glue f) x = fderiv ℝ (f i) x) ∧
    ∀ x, (∀ i, x ∉ S i) → glue f x = 0 ∧ fderiv ℝ (glue f) x = 0 := by
  let d := fun i => fderiv ℝ (f i)
  have hd (i : T) (x : X) : HasFDerivAt (f i) (d i x) x :=
    ((hf i).differentiable one_ne_zero x).hasFDerivAt
  have ho : ∀ i x, x ∉ S i → d i x = 0 := fderiv_off f S closed off
  have hval := glue_uniformly f S disj off fun ε hε =>
    (small ε hε).mono fun _ h x => (h x).1
  have hder := glue_uniformly d S disj ho fun ε hε =>
    (small ε hε).mono fun _ h x => (h x).2

  have hc : Continuous (glue d) := hder.continuous
    (Eventually.of_forall (fun s => continuous_finsetSum s
      (fun i _ => (hf i).continuous_fderiv one_ne_zero))).frequently
  have hlim : ∀ x, HasFDerivAt (glue f) (glue d x) x :=
    hasFDerivAt_of_tendstoUniformly hder
      (fun s x => HasFDerivAt.fun_sum (fun i _ => hd i x)) hval.tendsto_at
  exact ⟨contDiff_one_iff_hasFDerivAt.mpr ⟨_, hc, hlim⟩,
    fun i x hx => ⟨glue_on f S disj off hx, (hlim x).fderiv.trans (glue_on d S disj ho hx)⟩,
    fun x hx => ⟨glue_off f S off hx, (hlim x).fderiv.trans (glue_off d S ho hx)⟩⟩

end FirstDerivative
end HTFirst.Local

