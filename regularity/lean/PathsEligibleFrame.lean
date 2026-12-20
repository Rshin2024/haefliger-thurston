import PathsEligible

/-! Exact reserved-coordinate, subspace and ratio formulas for all
current and newly introduced horizontal labels. -/

noncomputable section
namespace HaefligerThurston.Paths.Run
open Wall Refinement Refinement.Tuples Fourier Fourier.Tower Smooth Sheets Assembly.Frame
open Assembly.Prism Real
open scoped Classical Diagram RealInnerProductSpace

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {ν : J} {t m a : ℕ} {R : Gauge.Rates}
  {x : Normal (Actual ι)} {Z : Run τ L ν t R m a x} {q u : Z.Key} {k : Manual.Symbol ι}

namespace Eligible
variable (e : Z.Eligible q)
include e

lemma start_frame :
    ∃ (xs : List Z.source.matrix.Index) (lo hi : ℝ),
      Z.low q≤lo ∧ hi≤Z.high q ∧
      Spectrum.VertexData (Launch.space Z.source.chart) xs lo hi q.2.1 := by
  obtain ⟨xs,lo,hi,_,b,c,_,v⟩ := e.geometry
  exact ⟨xs,lo,hi,b,c,(v.same q.2.1 List.mem_cons_self).start⟩

lemma preserves : Fourier.Slot.Preserves (Z.compress q) ((Z.label q).reserved:Set ι) := by
  obtain ⟨_,_,_,_,_,v⟩ := e.start_frame
  constructor
  · intro i h z
    have g := (v.motion z).2
    rw [e.placed List.mem_cons_self] at g
    have t := (Z.label q).coordinate g i h
    rw [PiLp.sub_apply,sub_eq_zero] at t
    exact t
  intro z h
  apply v.fixed
  intro w hw
  rw [e.placed List.mem_cons_self] at hw
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases g : i ∈ (Z.label q).reserved
  · rw [(Z.label q).coordinate hw i g,inner_zero_right]
  rw [h i g,inner_zero_left]

lemma contraction :
    ‖(Z.compress q).toContinuousLinearMap‖ ≤ 1 ∧
      ‖(Z.compress q).symm.toContinuousLinearMap‖ ≤ exp (Z.high q) ∧
      Z.low q ≤ Spectrum.lambda q.2.1 := by
  obtain ⟨_,_,_,h,t,v⟩ := e.start_frame
  exact ⟨v.contraction,v.reverse_cost.trans (exp_le_exp.mpr t),h.trans v.level⟩

lemma narrow (axis : Fourier.Slot.Axis ι) (a : axis.vector∈Z.subspace q) (z : Space ι) :
    |⟪axis.vector,Z.compress q z⟫| ≤ exp (-Z.low q)*‖z‖ := by
  obtain ⟨_,_,_,h,_,v⟩ := e.start_frame
  rw [compress,v.direction a,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul (exp_le_exp.mpr (neg_le_neg (h.trans v.level)))
    (by simpa [axis.unit] using abs_real_inner_le_norm axis.vector z)
    (abs_nonneg _) (exp_pos _).le

lemma axis_exists : ∃ v : Fourier.Slot.Axis ι, v.vector∈Z.subspace q := by
  obtain ⟨v,h,w⟩ := Submodule.exists_mem_ne_zero_of_ne_bot e.nonzero
  exact ⟨⟨_,norm_smul_inv_norm w⟩,(Z.subspace q).smul_mem _ h⟩

def axis (e : Z.Eligible q) := e.axis_exists.choose
lemma axis_mem : e.axis.vector∈Z.subspace q := e.axis_exists.choose_spec

lemma event_frame (h : (u,k)∈(Z.events q).support) :
    ∃ (xs : List Z.source.matrix.Index) (lo hi : ℝ), xs.length≤Q.d+2 ∧
      Z.low q≤lo ∧ hi≤Z.high q ∧
      Spectrum.EdgeData (Launch.space Z.source.chart) xs lo hi q.2.1 u.2.1 := by
  obtain ⟨xs,lo,hi,d,b,c,_,v⟩ := e.geometry
  refine ⟨xs,lo,hi,d,b,c,?_⟩
  have g : u.2.1 ∈ vertices q.2 := (e.moves h).1.2.2.subset List.mem_cons_self
  rcases List.mem_cons.mp g with g|g
  · rw [g];exact v.same _ List.mem_cons_self
  exact (List.pairwise_cons.mp v.pairs).1 _ g

lemma event_subspace (h : (u,k)∈(Z.events q).support) : Z.subspace q ≤ Z.subspace u := by
  obtain ⟨_,_,_,_,_,_,v⟩ := e.event_frame h
  exact v.blocks

lemma ratio_cost (h : (u,k)∈(Z.events q).support) :
    let L := (Z.compress q).symm.trans (Z.compress u)
    ‖L.toContinuousLinearMap‖ ≤ exp ((Q.d:ℝ)+2) ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ exp ((Q.d:ℝ)+2) := by
  obtain ⟨xs,_,_,d,_,_,v⟩ := e.event_frame h
  have n : (xs.length:ℝ)≤(Q.d:ℝ)+2 := by exact_mod_cast d
  exact ⟨v.direct.trans (exp_le_exp.mpr n),v.inverse.trans (exp_le_exp.mpr n)⟩

lemma ratio_on (h : (u,k)∈(Z.events q).support) {z : Space ι} (v : z ∈ Z.subspace q) :
    Z.compress u ((Z.compress q).symm z) =
      exp (Spectrum.lambda q.2.1-Spectrum.lambda u.2.1) • z := by
  obtain ⟨_,_,_,_,_,_,g⟩ := e.event_frame h
  exact g.ratio_on v

end Eligible

end HaefligerThurston.Paths.Run
