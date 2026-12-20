import FirstOrder.LGlue
import FiniteCritical.ComponentJets

/-! # Simultaneous disjoint sums with continuous spatial jets of arbitrary finite order -/
noncomputable section
namespace HTRange.Gluing
open Critical.Component Filter
open HTFirst.Local (glue glue_on glue_off glue_uniformly fderiv_off gluing)
open scoped Topology ContDiff

variable {I P X Y : Type} [TopologicalSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
theorem zero_jet (r : ℕ) (S : I → Set X)
    (disj : Pairwise (fun i j => Disjoint (S i) (S j)))
    (f : I → P → X → Y)
    (reg : ∀ i, Jets r (f i))
    (off : ∀ i t x, x ∉ S i → f i t x = 0)
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite,
      ∀ t (j : ℕ), j ≤ r → ∀ x, ‖iteratedFDeriv ℝ j (f i t) x‖ ≤ ε) :
    Joint (fun t => glue (fun i => f i t)) 0 := by
  have value : Continuous (fun z : P × X => glue (fun i => f i z.1) z.2) := by
    let F := fun i (z : P × X) => f i z.1 z.2
    let U : I → Set (P × X) := fun i => Prod.snd ⁻¹' S i
    have hd : Pairwise (fun i j => Disjoint (U i) (U j)) := by
      intro i j hij
      exact Set.disjoint_left.mpr fun _ ha hb => Set.disjoint_left.mp (disj hij) ha hb
    have hv := glue_uniformly F U hd (fun i z h => off i _ _ h)
      (fun ε hε => (small ε hε).mono fun i hi z => by
        simpa only [norm_iteratedFDeriv_zero] using hi z.1 0 (Nat.zero_le _) z.2)
    exact hv.continuous (Eventually.of_forall (fun s => continuous_finsetSum s
      (fun i _ => (reg i).value))).frequently
  exact (continuousMultilinearCurryFin0 ℝ X Y).symm.continuous.comp value

theorem disjoint_jets (r : ℕ) (S : I → Set X)
    (closed : ∀ i, IsClosed (S i))
    (disj : Pairwise (fun i j => Disjoint (S i) (S j)))
    (f : I → P → X → Y)
    (reg : ∀ i, Jets r (f i))
    (off : ∀ i t x, x ∉ S i → f i t x = 0)
    (small : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite,
      ∀ t (j : ℕ), j ≤ r → ∀ x, ‖iteratedFDeriv ℝ j (f i t) x‖ ≤ ε) :
    Jets r (fun t => glue (fun i => f i t)) := by
  induction r generalizing Y with
  | zero =>
    have h := zero_jet 0 S disj f reg off small
    refine ⟨?_,?_⟩
    · intro t
      have hv : Continuous (fun z : P × X => glue (fun i => f i z.1) z.2) :=
        (continuousMultilinearCurryFin0 ℝ X Y).continuous.comp h
      rw [Nat.cast_zero, contDiff_zero]
      exact hv.comp ((continuous_const (y:=t)).prodMk continuous_id)
    · intro j hj
      obtain rfl := Nat.eq_zero_of_le_zero hj
      exact h
  | succ r ih =>
    let d := fun i t => fderiv ℝ (f i t)
    have doff (i : I) (t : P) (x : X) (hx : x ∉ S i) : d i t x = 0 :=
      fderiv_off (fun j => f j t) S closed (fun j y => off j t y) i x hx
    have glueOne (t : P) : ContDiff ℝ 1 (glue (fun i => f i t)) ∧
        fderiv ℝ (glue (fun i => f i t)) = glue (fun i => d i t) := by
      have h1 : ∀ i, ContDiff ℝ 1 (f i t) :=
        fun i => ((reg i).regular t).of_le (by simp)
      obtain ⟨hr,hon,hoff⟩ := gluing (fun i => f i t) S closed disj h1
        (fun i x => off i t x) (fun ε hε => (small ε hε).mono fun i hi x => by
          exact ⟨by simpa only [norm_iteratedFDeriv_zero] using hi t 0 (Nat.zero_le _) x,
            by simpa only [norm_iteratedFDeriv_one] using hi t 1 (by omega) x⟩)
      refine ⟨hr,?_⟩
      funext x
      by_cases h : ∃ i, x ∈ S i
      · obtain ⟨i,hi⟩ := h
        exact (hon i x hi).2.trans
          (glue_on (fun i => d i t) S disj (fun j y => doff j t y) hi).symm
      · have hn : ∀ i, x ∉ S i := fun i hx => h ⟨i,hx⟩
        exact (hoff x hn).2.trans
          (glue_off (fun i => d i t) S (fun j y => doff j t y) hn).symm
    have ds : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite,
        ∀ t (j : ℕ), j ≤ r → ∀ x, ‖iteratedFDeriv ℝ j (d i t) x‖ ≤ ε := by
      intro ε he
      filter_upwards [small ε he] with i hi
      intro t j hj x
      rw [show d i t = fderiv ℝ (f i t) from rfl, norm_iteratedFDeriv_fderiv]
      exact hi t _ (Nat.succ_le_succ hj) x
    have hd : Jets r (fun t => glue (fun i => d i t)) :=
      ih d (fun i => (reg i).derivative) doff ds
    refine ⟨?_,?_⟩
    · intro t
      rw [Nat.cast_succ, contDiff_succ_iff_fderiv, (glueOne t).2]
      exact ⟨(glueOne t).1.differentiable one_ne_zero, by simp, hd.regular t⟩
    · intro j hj
      cases j with
      | zero => exact zero_jet (r+1) S disj f reg off small
      | succ j =>
        unfold Joint
        simp_rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,fun t => (glueOne t).2]
        exact (continuousMultilinearCurryRightEquiv' ℝ j X Y).symm.continuous.comp
          (hd.joint j (Nat.le_of_succ_le_succ hj))

end HTRange.Gluing
