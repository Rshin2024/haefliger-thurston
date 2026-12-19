import PathsEligibleFrame

/-! At the original root the full compression is precisely the scalar
dilation by the prescribed first integer level. -/

noncomputable section
namespace HaefligerThurston.Paths.Run
open Wall Refinement Refinement.Tuples Fourier Fourier.Tower Smooth Sheets Assembly.Frame
open Real
open scoped Classical Diagram RealInnerProductSpace

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {ν : J} {t m a : ℕ} {R : Gauge.Rates}
  {x : Normal (Actual ι)} (Z : Run τ L ν t R m a x)

omit [Nonempty ι] [DecidableEq ι] in
lemma no_directions_lost {p : ℕ} (g : Localize.Label ι p) (u : g.budget 0) :
    g.directions = ⊤ := by
  have a : Fintype.card g.Factors=0 := by
    unfold Localize.Label.budget at u
    simp only [Localize.Label.Factors,Fintype.card_sum,Fintype.card_coe]
    omega
  let _ : IsEmpty g.Factors := Fintype.card_eq_zero_iff.mp a
  have e : Set.range g.row=∅ := Set.eq_empty_of_forall_notMem (by rintro _ ⟨x,_⟩;exact isEmptyElim x)
  rw [Localize.Label.directions,Localize.Label.span,e,Submodule.span_empty]
  simp

lemma start_full : Launch.space Z.source.chart Z.source.matrix.root=⊤ := by
  have h := Z.source.chart.budget Z.source.matrix.root
  rw [Z.source.matrix.bottom] at h
  rw [Launch.space,no_directions_lost _ h,ite_self]

lemma start_first (i : ι) : (Z.label Z.start).first i=Graph.primary Q.d :=
  Z.source.chart.start i

lemma start_empty : Z.flags Z.start = [] := Z.source.launch.root

lemma start_frame :
    (Z.compress Z.start).toContinuousLinearMap =
      exp (-(L.ρ (Tower.start ν):ℝ)) • (1 : Space ι →L[ℝ] Space ι) := by
  have a := Alphabet.base_frame ((Adjust.levels τ L ν).levels Z.source.matrix.stage)
    (Launch.space Z.source.chart) Z.source.matrix.h (Q.d+1) Z.source.matrix.root
  rw [Z.start_full,Submodule.starProjection_top'] at a
  have e : ((Adjust.levels τ L ν).levels Z.source.matrix.stage).rho
      (((Adjust.levels τ L ν).levels Z.source.matrix.stage).stage Z.source.matrix.root) =
      L.ρ (Tower.start ν) := by
    change L.ρ (ν,Z.source.matrix.stage Z.source.matrix.root) = _
    rw [Z.source.matrix.first];rfl
  rw [e,sub_smul,one_smul,add_sub_cancel] at a
  exact a

lemma start_apply (z : Space ι) :
    Z.compress Z.start z = exp (-(L.ρ (Tower.start ν):ℝ)) • z :=
  DFunLike.congr_fun Z.start_frame z

end HaefligerThurston.Paths.Run
