import PrefixPhaseEstimate
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
/-!
# Identifying the lift integral with the Fourier coefficient on the torus
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase
open MeasureTheory Set Filter UnitAddTorus Evaluation Smooth
open scoped Topology ContDiff RealInnerProductSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev standard (ι : Type) [Fintype ι] : Frame ι := (EuclideanSpace.basisFun ι ℝ).toBasis

def freq (n : ι → ℤ) : Space ι := WithLp.toLp 2 (fun i => (n i:ℝ))
def project (x : Space ι) : UnitAddTorus ι := fun i => (x i : UnitAddCircle)

lemma freq_dual (n : ι → ℤ) : Dual (standard ι) (freq n) := by
  intro i
  refine ⟨n i,?_⟩
  rw [standard, OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,
    real_inner_comm,EuclideanSpace.inner_single_left]
  simp [freq]

omit [Fintype ι] [DecidableEq ι] in
lemma neg_freq (n : ι → ℤ) : freq (-n) = -freq n := by
  ext i
  simp [freq]

omit [DecidableEq ι] in
lemma mFourier_value (n : ι → ℤ) (x : Space ι) :
    mFourier n (project x) = char (freq n) x := by
  simp only [mFourier,project,ContinuousMap.coe_mk,fourier_coe_apply,Complex.ofReal_one,div_one,char,
    PiLp.inner_apply,Real.inner_apply,Complex.ofReal_mul,Complex.ofReal_sum]
  rw [Finset.mul_sum,Finset.sum_mul,Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  simp [freq];congr 1;ring

omit [DecidableEq ι] in
lemma project_quotient (ι : Type) [Fintype ι] :
    Topology.IsQuotientMap (project (ι:=ι)) := by
  let f := fun (_ : ι) (x : ℝ) => (x : UnitAddCircle)
  have ho (i : ι) : IsOpenMap (f i) := QuotientAddGroup.isOpenMap_coe
  have hs (i : ι) : Function.Surjective (f i) := QuotientAddGroup.mk_surjective
  have hh := IsOpenMap.piMap (f:=f) ho (Eventually.of_forall hs)
  have he : IsOpenMap (project (ι:=ι)) :=
    hh.comp (PiLp.homeomorph 2 (fun _ : ι => ℝ)).isOpenMap
  apply he.isQuotientMap
  · exact continuous_pi (fun i =>
      (AddCircle.continuous_mk' (1:ℝ)).comp (EuclideanSpace.proj (𝕜:=ℝ) i).continuous)
  · intro t
    choose x hx using fun i => hs i (t i)
    exact ⟨WithLp.toLp 2 x,funext hx⟩

lemma period_fiber {x y : Space ι} (h : project x = project y) : x-y ∈ Lattice (standard ι) := by
  rw [←basis_repr (x-y)]
  change (∑ i, (x-y) i • unit i) ∈ Submodule.span ℤ (Set.range (standard ι))
  apply Submodule.sum_mem;intro i _
  have e : (((x-y) i:ℝ) : UnitAddCircle) = 0 := by
    rw [PiLp.sub_apply,AddCircle.coe_sub,sub_eq_zero]
    exact congrFun h i
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp e
  simp only [zsmul_eq_mul,mul_one] at hn
  rw [←hn,Int.cast_smul_eq_zsmul]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨i,by rw [standard,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply];rfl⟩

lemma descends {f : Space ι → ℂ} (hf : Continuous f) (hp : Periodic (standard ι) f) :
    ∃ g : C(UnitAddTorus ι, ℂ), ∀ x, g (project x) = f x := by
  obtain ⟨u,hu⟩ := (project_quotient ι).surjective.hasRightInverse
  have he : (f ∘ u) ∘ project = f := by
    funext x
    have h := period_fiber (hu (project x))
    have v := hp ⟨_,h⟩ x
    change f (u (project x) - x + x) = _ at v
    rw [sub_add_cancel] at v
    exact v
  exact ⟨⟨f ∘ u,(project_quotient ι).continuous_iff.mpr (he.symm ▸ hf)⟩,congrFun he⟩

omit [DecidableEq ι] in
lemma tile_ae (ι : Type) [Fintype ι] :
    {x : ι → ℝ | ∀ i, x i ∈ Ioc 0 1} =ᵐ[volume] {x : ι → ℝ | ∀ i, x i ∈ Ico 0 1} := by
  have e : ∀ᵐ x : ℝ, x ∈ Ioc (0:ℝ) 1 ↔ x ∈ Ico (0:ℝ) 1 :=
    (Ioc_ae_eq_Icc.trans Ico_ae_eq_Icc.symm).mem_iff
  have h : ∀ᵐ x : ι → ℝ, ∀ i, x i ∈ Ioc (0:ℝ) 1 ↔ x i ∈ Ico (0:ℝ) 1 := by
    rw [volume_pi,ae_all_iff]
    exact fun i => (Measure.quasiMeasurePreserving_eval (fun _ : ι => (volume : Measure ℝ)) i).ae e
  filter_upwards [h] with x hx
  exact propext (forall_congr' hx)

omit [DecidableEq ι] in
lemma tile_image (ι : Type) [Fintype ι] :
    WithLp.toLp 2 '' {x : ι → ℝ | ∀ i, x i ∈ Ico 0 1} = tile (standard ι) := by
  ext x
  rw [tile,ZSpan.mem_fundamentalDomain]
  constructor
  · rintro ⟨y,hy,rfl⟩ i
    simpa [standard] using hy i
  · intro h
    refine ⟨x.ofLp,fun i => ?_,rfl⟩
    simpa [standard] using h i

omit [DecidableEq ι] in
lemma coefficient_eq {f : Space ι → ℂ} {g : C(UnitAddTorus ι,ℂ)}
    (h : ∀ x, g (project x) = f x) (n : ι → ℤ) :
    Lift.coefficient volume (standard ι) (freq n) f = mFourierCoeff g n := by
  rw [mFourierCoeff_eq_integral _ _ (fun _ => 0)]
  simp only [zero_add,smul_eq_mul]
  rw [setIntegral_congr_set (tile_ae ι), Lift.coefficient,←tile_image,
    (PiLp.volume_preserving_toLp ι).setIntegral_image_emb
      (PiLp.homeomorph 2 (fun _ : ι => ℝ)).symm.measurableEmbedding]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  change char _ (WithLp.toLp 2 x) * f _ =
    mFourier (-n) (project (WithLp.toLp 2 x)) * g (project (WithLp.toLp 2 x))
  rw [mFourier_value,neg_freq,h]

theorem sum_lift {f : Space ι → ℂ} (hf : Continuous f) (hp : Periodic (standard ι) f)
    (hs : Summable (fun n => Lift.coefficient volume (standard ι) (freq n) f)) (x : Space ι) :
    HasSum (fun n => Lift.coefficient volume (standard ι) (freq n) f * char (freq n) x) (f x) := by
  obtain ⟨g,hg⟩ := descends hf hp
  simp only [coefficient_eq hg] at hs ⊢
  simpa only [smul_eq_mul,mFourier_value,hg] using hasSum_mFourier_series_apply_of_summable
    (f:=g) hs (project x)

end HaefligerThurston.Prefix.Phase
