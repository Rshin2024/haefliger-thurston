import SlitMark

/-!
# Turning a physical strip to the first coordinate

On a first-coordinate strip the projected point differs from the
given point by at most C times the strip width. Thus the extra
conditions can be read on the passive hyperplane with no rank test.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Coordinates
open Rapid Filter Real Metric Set

variable {I E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a : Weight I} {w : Witness a} {R : ℝ}
  (B : Coordinates I E (ℝ × P)) (U : Shape I E)

def normal : Test I E ℝ where
  L i := (ContinuousLinearMap.fst ℝ ℝ P).comp (B.e i).toContinuousLinearMap
  bound := B.C
  positive := B.positive
  norm i := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)).trans (B.forward i))

def side : Test I P E where
  L i := (B.e i).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ ℝ P)
  bound := B.C
  positive := B.positive
  norm i := by
    apply ContinuousLinearMap.opNorm_le_bound _ B.positive.le
    intro y
    apply (B.rev.norm i (0,y)).trans
    rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact le_rfl

def strip : Shape I E := ⟨B.normal.strips,B.normal.strips_admissible⟩

def profile : Profile I P := (U.pull B.side).data

theorem profile_ok : (B.profile U).Admissible := (U.pull B.side).ok

def chartRegion (a : Weight I) := (B.profile U).region (B.profile_ok U) a

lemma dist_project (i : I) (z : ℝ × P) :
    dist ((B.e i).symm z) (B.side.L i z.2) ≤ B.C * |z.1| := by
  apply (B.rev.distance i z (0,z.2)).trans
  rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg,dist_zero_right,Real.norm_eq_abs]
  exact le_rfl

lemma chart_zone (w : Witness a) (R : ℝ) (i : I) (z : ℝ × P) :
    z ∈ (B.chartRegion U a).zone w R i ↔
      (‖z.1‖ ≤ exp (-w.val i)*R ∧ ‖z.2‖ ≤ R) ∧
        B.side.L i z.2 ∈ U.data.allows i (w.val i) R :=
  and_congr box_iff Iff.rfl

lemma physical_zone (w : Witness a) (R : ℝ) (i : I) (z : E) :
    z ∈ ((B.strip.meet U).solid a).zone w R i ↔
      ‖z‖ ≤ R ∧ ‖(B.e i z).1‖ ≤ exp (-w.val i)*R ∧ z ∈ U.data.allows i (w.val i) R :=
  and_congr mem_closedBall_zero_iff (and_congr (B.normal.strip_iff ..) Iff.rfl)

theorem into_chart (a : Weight I) :
    (B.strip.meet U).mark a ≤ (B.chartRegion U a).mark.comap (B.maps a) := by
  apply B.fits
  intro w r hr
  obtain ⟨s,hs,hS⟩ := U.ok.buffer a w (B.C*r) r hr
  let t := max r (max (B.C*r) s)
  refine ⟨t,hr.trans (le_max_left ..),?_⟩
  filter_upwards [hS] with i hi
  intro z hz
  obtain ⟨hx,hy,hu⟩ := (B.physical_zone U w r i z).mp hz
  apply (B.chart_zone U _ _ _ _).mpr
  have hg : ‖(B.e i z).2‖ ≤ B.C*r :=
    (norm_snd_le _).trans ((B.norm _ _).trans (mul_le_mul_of_nonneg_left hx B.positive.le))
  refine ⟨⟨hy.trans (mul_le_mul_of_nonneg_left (le_max_left ..) (exp_pos _).le),
    hg.trans ((le_max_left ..).trans (le_max_right ..))⟩,?_⟩
  apply U.data.grow le_rfl hs ((le_max_right ..).trans (le_max_right ..))
  apply hi z hu
  have he := B.dist_project i (B.e i z)
  rw [ContinuousLinearEquiv.symm_apply_apply,← Real.norm_eq_abs] at he
  rw [dist_comm,mul_assoc,mul_comm r]
  exact he.trans (mul_le_mul_of_nonneg_left hy B.positive.le)

theorem from_chart (a : Weight I) :
    (B.chartRegion U a).mark ≤ ((B.strip.meet U).mark a).comap (B.rev.maps a) := by
  apply B.rev.fits
  intro w r hr
  obtain ⟨s,hs,hS⟩ := U.ok.buffer a w (B.C*r) r hr
  let t := max r (max (B.C*r) s)
  refine ⟨t,hr.trans (le_max_left ..),?_⟩
  filter_upwards [hS] with i hi
  intro z hz
  obtain ⟨⟨hx,hy⟩,hu⟩ := (B.chart_zone U w r i z).mp hz
  apply (B.physical_zone U _ _ _ _).mpr
  have hg : ‖z‖ ≤ r := by
    rw [Prod.norm_def]
    exact max_le (hx.trans (mul_le_of_le_one_left hr
      (exp_le_one_iff.mpr (neg_nonpos.mpr (w.nonneg i))))) hy
  change ‖(B.e i).symm z‖ ≤ t ∧ ‖(B.e i ((B.e i).symm z)).1‖ ≤ _ ∧ _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨((B.rev.norm _ _).trans (mul_le_mul_of_nonneg_left hg B.positive.le)).trans
    ((le_max_left ..).trans (le_max_right ..)),
    hx.trans (mul_le_mul_of_nonneg_left (le_max_left ..) (exp_pos _).le),?_⟩
  apply U.data.grow le_rfl hs ((le_max_right ..).trans (le_max_right ..))
  apply hi _ hu
  rw [mul_assoc,mul_comm r]
  exact (B.dist_project i z).trans (mul_le_mul_of_nonneg_left
    (by rwa [← Real.norm_eq_abs]) B.positive.le)

def turn (a : Weight I) :
    (B.strip.meet U).mark a ≃* (B.chartRegion U a).mark :=
  B.restrict a _ _ (B.into_chart U a) (B.from_chart U a)

end HaefligerThurston.ThinArray.Slit.Coordinates
