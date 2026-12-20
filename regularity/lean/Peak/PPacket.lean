import Peak.PAnalytic
import FiniteCritical.CalculusJacobian

/-! The packet is uniformly continuous on a compact set separated from
the zero covector. All three reported components use the same modulus. -/
noncomputable section
namespace Peak.P
open Metric

private theorem packet_trans {d : Shape} {X : Type} [TopologicalSpace X]
    {A : X → Matrix d} {θ : X → E d} (hA : Continuous A) (hθ : Continuous θ) :
    Continuous (fun x => trans (A x) (θ x)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : I d => ℝ)).comp
  apply continuous_pi
  intro i
  exact hθ.inner (hA.clm_apply (continuous_const (y := basis i)))

private theorem packet_continuous {d : Shape} {X : Type} [TopologicalSpace X]
    (a : ℝ) {b w c : X → ℝ} {A : X → Matrix d} {θ : X → E d}
    (hb : Continuous b) (hw : Continuous w) (hc : Continuous c)
    (hA : Continuous A) (hθ : Continuous θ) (hn : ∀ x, trans (A x) (θ x) ≠ 0) :
    Continuous (fun x => pkt a (b x) (w x) (c x) (A x) (θ x)) := by
  have ht := packet_trans hA hθ
  have hu : Continuous (fun x => dual (trans (A x) (θ x))) :=
    ((ht.norm.pow 2).inv₀ (fun x => pow_ne_zero 2 (norm_ne_zero_iff.mpr (hn x)))).smul ht
  have hd : Continuous (fun x => (A x).det) :=
    (Critical.Calculus.det_smooth (E d)).continuous.comp hA
  have hab := (continuous_const (y := a)).mul hb
  have ham : Continuous (fun x => ampT (A x) (θ x)) := by
    apply continuous_pi
    intro l
    apply hd.mul
    apply continuous_finsetProd
    intro j _
    exact (PiLp.continuous_apply 2 (fun _ : I d => ℝ) (l j)).comp hu
  exact (((hab.mul hw).mul hc).smul ham).prodMk
    ((((hab.mul hw).mul hd).mul (hu.norm.pow d.d)).prodMk
      (((((hab.pow 2).mul hw).mul (hc.pow 2)).mul (hd.pow 2)).mul (hu.norm.pow (2*d.d))))

private abbrev PacketParam (d : Shape) := ℝ × ℝ × ℝ × Matrix d × E d

theorem packet_bounds (d : Shape) : PacketBounds d := by
  intro a C _ hC
  let := FiniteDimensional.proper ℝ (Matrix d)
  let K := closedBall (0 : PacketParam d) (C+1) ∩
    {x : PacketParam d | 1 ≤ (C+1) * ‖trans x.2.2.2.1 x.2.2.2.2‖}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right
      (isClosed_le continuous_const (continuous_const.mul
        (packet_trans (d := d) continuous_snd.snd.snd.fst continuous_snd.snd.snd.snd).norm))
  have mem {b w c : ℝ} {A : Matrix d} {θ : E d}
      (hb : |b| ≤ 1) (hw : |w| ≤ C) (hc : |c| ≤ 1)
      (hA : MatOK C A) (hθ : ‖θ‖ = 1) : (b,w,c,A,θ) ∈ K := by
    refine ⟨?_, hθ ▸ hA.lower θ⟩
    have h := le_add_of_nonneg_right (a := C) zero_le_one
    simp only [mem_closedBall, dist_zero_right, Prod.norm_mk, max_le_iff, Real.norm_eq_abs]
    exact ⟨hb.trans (hC.trans h), hw.trans h, hc.trans (hC.trans h), hA.upper,
      hθ.le.trans (hC.trans h)⟩
  let f := fun x : PacketParam d => pkt a x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
  have hf : ContinuousOn f K := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    apply packet_continuous a continuous_subtype_val.fst continuous_subtype_val.snd.fst
      continuous_subtype_val.snd.snd.fst continuous_subtype_val.snd.snd.snd.fst
      continuous_subtype_val.snd.snd.snd.snd
    intro x hx
    have h : 1 ≤ (C+1) * ‖trans x.val.2.2.2.1 x.val.2.2.2.2‖ := x.property.2
    rw [hx, norm_zero, mul_zero] at h
    exact (not_le.mpr zero_lt_one) h
  constructor
  · obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hf
    refine ⟨max 1 M, le_max_left .., ?_⟩
    intro b w c A θ hb hw hc hA hθ
    exact (hM _ (mem hb hw hc hA hθ)).trans (le_max_right ..)
  · intro ε he
    obtain ⟨δ, hδ, h⟩ :=
      Metric.uniformContinuousOn_iff_le.mp (hK.uniformContinuousOn_of_continuous hf) ε he
    refine ⟨δ, hδ, ?_⟩
    intro b w c b' w' c' A A' θ hb hw hc hA hθ hb' hw' hc' hA' db dw dc dA
    rw [← dist_eq_norm]
    apply h _ (mem hb hw hc hA hθ) _ (mem hb' hw' hc' hA' hθ)
    simp only [Prod.dist_eq, max_le_iff, Real.dist_eq, dist_self]
    exact ⟨db, dw, dc, by rwa [dist_eq_norm], hδ.le⟩

end Peak.P
