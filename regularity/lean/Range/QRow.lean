import Range.QScale
import Range.QPerm

/-! # Legal addresses and a single simultaneous compactly supported plot -/
noncomputable section
namespace HTRange.Grid
open Filter FiniteTransport Critical Component Shift Equiv
open scoped Topology

variable {p B n k r : ℕ} {D : Set (Addr p)}

theorem depth_cofinite (hD : ∀ a ∈ D, Legal B a) :
    Tendsto (fun a : D => a.val.1) cofinite atTop := by
  rw [← Nat.cofinite_eq_atTop]
  apply Tendsto.cofinite_of_finite_preimage_singleton
  intro m
  let f := fun v : Fin p → Fin (B^m+1) => (m,fun i => (v i).val)
  have h := (Set.finite_range f).preimage (Subtype.val_injective (p := (· ∈ D))).injOn
  refine h.subset ?_
  intro a ha
  have e : a.val.1 = m := ha
  subst m
  exact ⟨fun i => ⟨a.val.2 i,Nat.lt_succ_of_le (hD _ a.property i)⟩,rfl⟩

theorem scalar_decay (hD : ∀ a ∈ D, Legal B a) (C : ℝ) :
    Tendsto (fun a : D => C * (1/2:ℝ)^(a.val.1+1)) cofinite (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).comp (depth_cofinite hD)
  simpa only [Function.comp_def, pow_succ, zero_mul, mul_zero] using
    (tendsto_const_nhds (x:=C)).mul (h.mul (tendsto_const_nhds (x:=(1/2:ℝ))))

theorem place_row (hr : 1 ≤ r) (hB : 2 ≤ B) (g : Grid p n (r-1) B)
    (hD : ∀ a ∈ D, Legal B a) (hc : IsCompact (g.K D))
    (sep : Pairwise fun a b : D => Disjoint (g.slot a.val) (g.slot b.val))
    (f : D → XObj n r Set.univ k) {C : ℝ}
    (small : ∀ a, SizeX (C / (B:ℝ)^a.val.1) (f a)) :
    ∃ u : XObj n r (g.K D) k, g.PlacesX D f u := by
  let S := fun a : D => g.slot a.val
  let F := fun (a : D) (t : Δ k) => g.inside a.val ((f a).val.val t)
  have reg (a : D) : Family r (F a) := g.inside_family _ (small a)
  have supp (a : D) (t : Δ k) : Supported (S a) (F a t) :=
    g.inside_supported a.val ((small a).support t)
  have tail : Gluing.SmallTail r F := by
    intro ε he
    filter_upwards [(scalar_decay hD (|C| * (B:ℝ))).eventually (gt_mem_nhds he)] with a ha
    intro t j hj x
    exact (g.inside_size a.val hr hB (small a) t j hj x).trans ha.le
  have sc (a : D) : IsClosed (S a) := Metric.isClosed_closedBall
  have cover (a : D) : S a ⊆ g.K D :=
    fun _ hx => subset_closure (Set.mem_iUnion₂.mpr ⟨a.val,a.property,hx⟩)
  obtain ⟨u,hu,hk,hon,hoff⟩ := Gluing.placed hr sc sep hc cover supp reg tail
  have start : u (origin k) = 1 := by
    apply Equiv.ext
    intro x
    by_cases h : ∃ a : D, x ∈ S a
    · obtain ⟨a,ha⟩ := h
      rw [hon a _ _ ha]
      simp only [F,inside,(f a).val.start,mul_one,mul_inv_cancel]
    · exact hoff _ x (fun a hx => h ⟨a,hx⟩)
  refine ⟨⟨⟨u,hu,start⟩,g.K D,hc,Set.Subset.rfl,hk⟩,?_,hoff⟩
  intro a s x hx
  exact (hon a s _ ((g.chart_mem _ _).mpr hx)).trans (g.read_inside _ _ _)

end HTRange.Grid
