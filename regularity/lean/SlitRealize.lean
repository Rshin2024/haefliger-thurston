import SlitLift

/-!
# Realizing profiles by genuine cuttable regions in the ambient space
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Profile
open Rapid Set Filter Metric Real

variable {I P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a : Weight I} {w : Witness a} {A B : Profile I P}

structure Admissible (A : Profile I P) : Prop where
  slack : ∀ (a : Weight I) (w : Witness a) (R : ℝ), 0 ≤ R → ∃ S : ℝ, 0 ≤ S ∧
    ∀ᶠ i in cofinite, ∀ x ∈ A.allows i (w.val i) R, ∀ y : P, dist y x ≤ exp (-w.val i) →
      y ∈ A.allows i (w.val i) S
  cutoff : ∀ (a : Weight I) (w : Witness a) (R : ℝ), 0 ≤ R →
    ∃ (S : ℝ) (c : I → P → ℝ), 0 ≤ S ∧ CostField w c ∧
      ∀ᶠ i in cofinite, (∀ x ∈ A.allows i (w.val i) R, c i x = 1) ∧
        (∀ x ∉ A.allows i (w.val i) S, c i x = 0)

def region (A : Profile I P) (h : A.Admissible) (a : Weight I) : Region a (ℝ × P) where
  zone w R i := A.zone (w.val i) R i
  grow := fun {_ _} e {_ _} hr hs i _ hz => ⟨box_le (e i) hr hs hz.1,A.grow (e i) hr hs hz.2⟩
  slack w R hr := by
    obtain ⟨S,hs,hS⟩ := h.slack a w R hr
    refine ⟨max (R+1) S,hs.trans (le_max_right ..),?_⟩
    filter_upwards [hS] with i hi
    intro x hx y hy
    rw [Prod.dist_eq] at hy
    exact ⟨box_le le_rfl (by positivity : 0 ≤ R+1) (le_max_left ..)
      (box_slack (w.nonneg i) hx.1 (by rwa [Prod.dist_eq])),
      A.grow le_rfl hs (le_max_right ..) (hi _ hx.2 _ (le_of_max_le_right hy))⟩

def intersect (A B : Profile I P) : Profile I P where
  allows i t R := A.allows i t R ∩ B.allows i t R
  grow := fun {_ _ _ _ _} e hr hs => inter_subset_inter (A.grow e hr hs) (B.grow e hr hs)
  radial := fun {_ _ _ _} hu hU _ h =>
    ⟨A.radial hu hU _ h.1,B.radial hu hU _ h.2⟩
  central a w R hr := by
    obtain ⟨S,hs,hS⟩ := A.central a w R hr
    obtain ⟨T,ht,hT⟩ := B.central a w R hr
    refine ⟨max S T,hs.trans (le_max_left ..),?_⟩
    filter_upwards [hS,hT] with i hi hj
    exact fun _ h => ⟨A.grow le_rfl hs (le_max_left ..) (hi h),
      B.grow le_rfl ht (le_max_right ..) (hj h)⟩

theorem Admissible.intersect (h : A.Admissible) (k : B.Admissible) :
    (A.intersect B).Admissible where
  slack a w R hr := by
    obtain ⟨S,hs,hS⟩ := h.slack a w R hr
    obtain ⟨T,ht,hT⟩ := k.slack a w R hr
    refine ⟨max S T,hs.trans (le_max_left ..),?_⟩
    filter_upwards [hS,hT] with i hi hj
    exact fun _ hx _ e => ⟨A.grow le_rfl hs (le_max_left ..) (hi _ hx.1 _ e),
      B.grow le_rfl ht (le_max_right ..) (hj _ hx.2 _ e)⟩
  cutoff a w R hr := by
    obtain ⟨S,c,hs,hc,hS⟩ := h.cutoff a w R hr
    obtain ⟨T,d,ht,hd,hT⟩ := k.cutoff a w R hr
    refine ⟨max S T,_,hs.trans (le_max_left ..),hc.mul hd,?_⟩
    filter_upwards [hS,hT] with i hi hj
    constructor
    · intro x hx
      rw [Pi.mul_apply,hi.1 _ hx.1,hj.1 _ hx.2,one_mul]
    intro x hx
    rw [Pi.mul_apply]
    by_cases he : x ∈ A.allows i (w.val i) S
    · have hf : x ∉ B.allows i (w.val i) T := fun m =>
        hx ⟨A.grow le_rfl hs (le_max_left ..) he,B.grow le_rfl ht (le_max_right ..) m⟩
      rw [hj.2 _ hf,mul_zero]
    rw [hi.2 _ he,zero_mul]

variable [FiniteDimensional ℝ P]

theorem Admissible.cuttable (h : A.Admissible) (a : Weight I) : (A.region h a).Cuttable := by
  intro w R hr
  obtain ⟨S,c,hs,hc,hS⟩ := thin_cuttable a ℝ P w R hr
  obtain ⟨T,d,ht,hd,hT⟩ := h.cutoff a w R hr
  have hb := hs.trans (le_max_left S T)
  refine ⟨max S T,_,hb,hc.mul (hd.pre (ContinuousLinearMap.snd ℝ ℝ P)),?_⟩
  filter_upwards [hS,hT] with i hi hj
  refine ⟨?_,?_,max S T,fun _ hz =>
    mem_closedBall_zero_iff.mp (box_ball (w.nonneg i) hb hz.1)⟩
  · intro z hz
    change c i z * d i z.2 = 1
    rw [hi.1 _ hz.1,hj.1 _ hz.2,one_mul]
  intro z hz
  change c i z * d i z.2 = 0
  by_cases he : z ∈ box ℝ P (w.val i) S
  · have hf : z.2 ∉ A.allows i (w.val i) T := fun m =>
      hz ⟨box_le le_rfl hs (le_max_left ..) he,A.grow le_rfl ht (le_max_right ..) m⟩
    rw [hj.2 _ hf,mul_zero]
  rw [hi.2.1 _ he,zero_mul]

theorem Admissible.realized (h : A.Admissible) : A.Realized :=
  fun a => ⟨_,h.cuttable a,fun _ _ _ => rfl⟩

end HaefligerThurston.ThinArray.Slit.Profile
