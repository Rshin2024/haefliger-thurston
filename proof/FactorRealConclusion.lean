import FactorRealWordNorm

/-!
# The supported smooth small-commutator theorem

The low word, nonlinear transports, sharp bounds and fixed point have
all been constructed. The estimates use one list at every eligible
order, with a fixed finite derivative offset in the uniform version.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data Word
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {s m : ℕ} {F : Frame I m}

theorem frame_approximates (F : Frame I m) : Approximates μ m := by
  refine ⟨core I+1,?_⟩
  intro s hs
  obtain ⟨z⟩ := plan_exists μ F s hs
  obtain ⟨d,hd,small⟩ := z.admissible
  choose A hA ha using z.word_norms
  refine ⟨d,1,A,hd,zero_lt_one,fun i => (z.hD i).trans (hA i),?_⟩
  intro δ hδ hδ'
  rw [div_one]
  have H := small δ hδ hδ'
  obtain ⟨p⟩ := z.pass _ H.freq_pos
  let w := fun v => F.list δ (p.p v)
  refine ⟨⟨List.ofFn (F.left δ),w,fun _ _ => F.list_first _ _,?_,?_,
    (H.raw_family p).eval,fun _ hv => H.raw_support p hv,?_,?_,?_,?_⟩,List.length_ofFn⟩
  · intro i u hu
    obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hu
    exact (H.left_N i l).trans (mul_le_mul_of_nonneg_right (hA i) H.tpos.le)
  · intro i v hv t ht
    obtain ⟨l,rfl⟩ := List.mem_ofFn.mp ht
    exact (H.right_N p hv i l).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hA i) (apply_nonneg _ _)) H.tpos.le)
  · exact fun i v hv => (ha i H p v hv).1
  · exact fun i v hv => (ha i H p v hv).2.1
  · exact fun i v hv => (ha i H p v hv).2.2.1
  · exact fun i v hv => (ha i H p v hv).2.2.2

theorem euler_approximates : Approximates μ (Fintype.card I + 1) :=
  frame_approximates μ (Euler.frame I)

theorem low_frequency : LowFrequency μ (Fintype.card I + 1) :=
  low_of_approx (euler_approximates μ)

theorem available (a : Atlas (Space I)) :
    ∃ u : Schedule, u.low = Fintype.card I + 1 ∧ u.patches = a.m ∧
      Module.finrank ℝ (Space I)+2 ≤ 2*u.s ∧
      Jets.Available u (q μ u.s) (N μ u.s) (targets I) :=
  available_of_low a (low_frequency μ)

/-- Uniform supported factorization in the actual smooth group. -/
theorem estimate_for_atlas (a : Atlas (Space I)) :
    Nonempty (Rapid.Estimate (Space I) 1 (Fintype.card I + 1 + 2*a.m)) :=
  estimate_of_low a (low_frequency (volume : Measure (Space I)))

theorem euclidean_estimate (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    ∃ J : ℕ, Nonempty (Rapid.Estimate (EuclideanSpace ℝ I) 1 J) := by
  obtain ⟨a⟩ := has_atlas (Space I)
  exact ⟨_,estimate_for_atlas a⟩

theorem plane_estimate :
    ∃ J : ℕ, Nonempty (Rapid.Estimate (EuclideanSpace ℝ (Fin 2)) 1 J) :=
  euclidean_estimate (Fin 2)

end HaefligerThurston.Factor.Concrete
