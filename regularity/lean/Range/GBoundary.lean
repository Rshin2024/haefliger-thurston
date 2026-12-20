import Range.GNear
import Range.GData

/-! # Uniform injectivity and positive scale near the parameter boundary -/
noncomputable section
namespace HTRange.Geo
open FiniteTransport Critical.Component Metric Set
open scoped Topology

theorem rim_compact (h : ℕ) : IsCompact (rim h) := by
  have e : rim h = ⋃ i : Fin (h+1), {t : Δ h | t.val i = 0} := by
    ext t
    simp [rim]
  rw [e]
  exact (isClosed_iUnion_of_finite fun i =>
    isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const).isCompact

variable {n h r : ℕ} {K : Set (E n)}

/-- Use an auxiliary scale variable to obtain a uniform lower bound even
when the rim or the spatial set is empty. -/
private theorem margin {g : Δ h × E n → ℝ} (hg : Continuous g)
    (hK : IsCompact K) (hp : ∀ t ∈ rim h, ∀ x ∈ K, 0 < g (t,x)) :
    ∃ (V : Set (Δ h)) (η : ℝ), IsOpen V ∧ rim h ⊆ V ∧ 0 < η ∧
      ∀ t ∈ V, ∀ x ∈ K, 4 * η < g (t,x) := by
  let W := {p : ℝ × Δ h × E n | 4 * p.1 < g p.2}
  have ho : IsOpen W :=
    isOpen_lt (continuous_const.mul continuous_fst) (hg.comp continuous_snd)
  have hw : ({0} : Set ℝ) ×ˢ (rim h ×ˢ K) ⊆ W := by
    rintro ⟨a,t,x⟩ ⟨ha,ht,hx⟩
    change a = 0 at ha
    change 4 * a < g (t,x)
    rw [ha,mul_zero]
    exact hp t ht x hx
  obtain ⟨A,B,oA,oB,hA,hB,inc⟩ :=
    generalized_tube_lemma isCompact_singleton ((rim_compact h).prod hK) ho hw
  obtain ⟨V,U,oV,_,hV,hU,hVU⟩ := generalized_tube_lemma (rim_compact h) hK oB hB
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (oA.mem_nhds (hA (mem_singleton 0)))
  have hm : δ/2 ∈ A := hd (by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ)
  exact ⟨V,δ/2,oV,hV,half_pos hδ,fun t ht x hx =>
    show (δ/2,t,x) ∈ W from inc ⟨hm,hVU ⟨ht,hU hx⟩⟩⟩

theorem Field.boundary [NeZero n] (F : Field r h K) (hr : 1 ≤ r) (hK : IsCompact K) :
    ∃ (S : Set (Δ h)) (U : Set (E n)) (η : ℝ),
      IsCompact S ∧ rim h ⊆ interior S ∧ IsOpen U ∧ K ⊆ U ∧ 0 < η ∧
      (∀ t ∈ S, Set.InjOn (F.f t) U) ∧ ∀ t ∈ S, ∀ x ∈ K, ∃ a : ℝ,
        4 * η < a ∧ fderiv ℝ (F.f t) x = a • ContinuousLinearMap.id ℝ (E n) := by
  have hu : ∀ t ∈ rim h, ∀ x ∈ K, IsUnit (fderiv ℝ (F.f t) x) := by
    intro t ht x hx
    obtain ⟨a,ha,he⟩ := F.positive t ht x hx
    rw [he]
    refine ⟨⟨_,a⁻¹ • ContinuousLinearMap.id ℝ (E n),?_,?_⟩,rfl⟩
    · apply ContinuousLinearMap.ext
      intro v
      change a • a⁻¹ • v = v
      rw [smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    · apply ContinuousLinearMap.ext
      intro v
      change a⁻¹ • a • v = v
      rw [smul_smul,inv_mul_cancel₀ ha.ne',one_smul]
  obtain ⟨V,U,oV,oU,hV,hU,inj,_⟩ :=
    ChartOn.nearOn F.jets hr (rim_compact h) hK F.inj hu
  let u : E n := EuclideanSpace.single (0 : Fin n) 1
  let g := fun p : Δ h × E n => fderiv ℝ (F.f p.1) p.2 u 0
  have hg : Continuous g :=
    (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) 0).comp
      ((F.jets.lower hr).derivative.value.clm_apply (continuous_const (y := u)))
  have eval (t : Δ h) (x : E n) (a : ℝ)
      (e : fderiv ℝ (F.f t) x = a • ContinuousLinearMap.id ℝ (E n)) : g (t,x) = a := by
    change fderiv ℝ (F.f t) x u 0 = a
    rw [e]
    simp [u]
  have hp : ∀ t ∈ rim h, ∀ x ∈ K, 0 < g (t,x) := by
    intro t ht x hx
    obtain ⟨a,ha,he⟩ := F.positive t ht x hx
    rw [eval t x a he]
    exact ha
  obtain ⟨W,η,oW,hW,hη,lower⟩ := margin hg hK hp
  obtain ⟨S,hS,hs,hsub⟩ :=
    exists_compact_between (rim_compact h) (oV.inter oW) (subset_inter hV hW)
  refine ⟨S,U,η,hS,hs,oU,hU,hη,fun t ht => inj t (hsub ht).1,?_⟩
  intro t ht x hx
  obtain ⟨a,ha⟩ := F.scalar t x hx
  exact ⟨a,(lower t (hsub ht).2 x hx).trans_eq (eval t x a ha),ha⟩

end HTRange.Geo
