import Range.CData
import FiniteCritical.ComponentSubdivision

/-! Small ratios for every spatial derivative in an arbitrary compact parameter family. -/
noncomputable section
namespace HTRange.C

open Equiv Metric Set Filter Topology
open Critical Critical.Component Critical.Shift FiniteOrderTools.Rapid

variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MetricSpace T] [CompactSpace T] {R ε : ℝ} {r : ℕ}

omit [CompactSpace T] in
private theorem pair_family {p : T → Perm E} (hp : Family r p) :
    Family r (fun x : T × T => p x.1 * (p x.2)⁻¹) :=
  (hp.precomp continuous_fst).mul (hp.precomp continuous_snd).inv

private theorem pair_jet {p : T → Perm E} (hp : Family r p) (hR : ∀ t, Supported (closedBall (0:E) R) (p t))
    (k : ℕ) (hk : k ≤ r) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : T, dist s t < δ →
      ∀ x, ‖iteratedFDeriv ℝ k (((p s * (p t)⁻¹ : Perm E) : E → E) - id) x‖ ≤ ε := by
  let u := fun w : T × T => ((p w.1 * (p w.2)⁻¹ : Perm E) : E → E) - id
  let j := fun v : (T × T) × E => ‖iteratedFDeriv ℝ k (u v.1) v.2‖
  have hj : Continuous j := ((pair_family hp).displacement.joint k hk).norm
  have hu := (isCompact_univ.prod (isCompact_closedBall (0:E) R)).uniformContinuousOn_of_continuous
    hj.continuousOn
  obtain ⟨δ,hδ,e⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  refine ⟨δ,hδ,?_⟩
  intro s t hst x
  by_cases hx : x ∈ closedBall (0:E) R
  · have hd : dist ((s,t),x) ((t,t),x) < δ := by
      simp only [Prod.dist_eq,dist_self,max_lt_iff]
      exact ⟨⟨hst,hδ⟩,hδ⟩
    have hz : j ((t,t),x) = 0 := by
      change ‖iteratedFDeriv ℝ k (((p t * (p t)⁻¹ : Perm E) : E → E) - id) x‖ = 0
      rw [mul_inv_cancel]
      exact norm_le_zero_iff.mp ((Small.one k R (E:=E)).size x k le_rfl) ▸ by simp
    have g := e ((s,t),x) ⟨mem_univ _,hx⟩ ((t,t),x) ⟨mem_univ _,hx⟩ hd
    rw [hz,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ j ((s,t),x)
      from norm_nonneg _)] at g
    exact g.le
  have hs := (hR s).mul (hR t).inv
  have hoff : u (s,t) =ᶠ[𝓝 x] 0 := by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
    change (p s * (p t)⁻¹ : Perm E) y - y = 0
    rw [hs y hy,sub_self]
  exact (vanished hoff k k le_rfl).trans he.le

theorem nearby_ratio {p : T → Perm E} (hp : Family r p) (hR : ∀ t, Supported (closedBall (0:E) R) (p t))
    (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : T, dist s t < δ → Small r R ε (p s * (p t)⁻¹) := by
  choose d hd h using fun k : Fin (r+1) => pair_jet hp hR k.val (Nat.le_of_lt_succ k.isLt) he
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  refine ⟨d i,hd i,?_⟩
  intro s t hst
  have q := pair_family hp
  refine ⟨(hR s).mul (hR t).inv,q.jets.regular (s,t),q.back (s,t),?_⟩
  intro x k hk
  let l : Fin (r+1) := ⟨k,Nat.lt_succ_of_le hk⟩
  exact h l s t (hst.trans_le (hi _ (Finset.mem_univ _))) x

open FiniteTransport in
theorem tiny_radius {n k : ℕ} (x : XObj n r Set.univ k) :
    ∃ R δ : ℝ, 0 < δ ∧ ∀ a b : Δ k, dist a.val b.val < δ →
      Small r R (1/4) (x.val.val b * (x.val.val a)⁻¹) := by
  obtain ⟨R, hR⟩ := x.val.regular.support
  obtain ⟨δ, hδ, h⟩ := nearby_ratio x.val.regular hR (by norm_num : (0:ℝ) < 1/4)
  exact ⟨R, δ, hδ, fun a b hab => h b a (by rw [dist_comm]; exact hab)⟩

end HTRange.C
