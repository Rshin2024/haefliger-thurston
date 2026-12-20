import PrefixTaylorTail
/-!
# Near-injectivity of the exponential on a small finite-band ball

The bound depends on the radius only in the clock condition. The
comparison itself has a uniform factor of two.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Torus
open MeasureTheory Smooth Phase Set
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {F G : Field ι}
    {L B ε : ℝ}

omit [DecidableEq ι] in
lemma Regular.maximum (h : Regular F) : ∃ y, Small ‖F y‖ F := by
  let b := standard ι
  have hn : (closure (tile b)).Nonempty := by
    obtain ⟨v,hv,_⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b (0:Space ι)
    exact ⟨_,subset_closure hv⟩
  obtain ⟨y,_,hy⟩ := (ZSpan.fundamentalDomain_isBounded b).isCompact_closure.exists_isMaxOn
    hn h.smooth.continuous.norm.continuousOn
  refine ⟨y,fun x => ?_⟩
  obtain ⟨v,hv,_⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
  rw [←h.per v x]
  exact hy (subset_closure hv)

lemma Cube.close_of_omega (hl : 1 ≤ L) (hF : Cube L F) (hG : Cube L G)
    (hf : Small B F) (hg : Small B G) (hu : 6*loss ι L*B ≤ 1)
    (he : Near ε (omega F) (omega G)) : Near (2*ε) F G := by
  have hk := zero_le_one.trans (basic ι (zero_le_one.trans hl)).1
  have hb := hf.nn
  obtain ⟨x,hx⟩ := (hF.sub hG).toRegular.maximum
  let D := ‖F x-G x‖
  have hd : 0 ≤ D := norm_nonneg _
  have e : Near D F G := hx
  have ha := hF.toRegular.defect hG.toRegular e hf ((hF.sub hG).lip hl hx)
    (mul_nonneg hk hd) (hG.lip hl hg) (mul_nonneg hk hb) (by linarith)
  have h₀ : D ≤ loss ι L * D * B + loss ι L * B * (2 * D) + ε := by
    have u := norm_le_norm_sub_add ((F-G) x) (-((omega F-omega G) x))
    rw [sub_neg_eq_add,add_comm ((F-G) x),norm_neg] at u
    exact u.trans (add_le_add (ha x) (he x))
  exact e.mono (by linarith [mul_le_mul_of_nonneg_right hu hd])

lemma select_close (hl : 1 ≤ L) (hf : Continuous F) (hg : Cube L G)
    (he : Near ε F G) : Near (loss ι L * ε) (select L F) G := by
  have e := select_near hl hf hg.smooth.continuous he
  rwa [hg.fix (zero_le_one.trans hl)] at e

lemma select_residual (hl : 1 ≤ L) (hf : Continuous F) (hg : Cube L G)
    (he : Near ε F G) : Near ((1+loss ι L)*ε) F (select L F) :=
  (he.trans (select_close hl hf hg he).symm).mono (le_of_eq (by ring))

lemma recover_projection {N : ℕ} {t H : ℝ}
    (ht : 0<t) (hH : 0≤H) (hN : 2≤N) (F : Field ι) :
    total t N (encode t H N F) = select (nominal H N) F := by
  have hl : 0 ≤ nominal H N := by unfold nominal;positivity
  have hr (a) (_ : a ∈ Finset.Ico 1 N) := encode_regular t H N F a
  apply (total_regular t hr).ext (select_cube hl _).toRegular
  intro i k
  rw [total_modes t hr,select_modes]
  have e : Witness.body t N (table (encode t H N F) i) k =
      Witness.body t N (Witness.assign t H (modes F i)) k := by
    apply Finset.sum_congr rfl;intro a ha
    rw [table,encode_modes t hH ha]
  rw [e]
  split
  next hk => exact Witness.body_assign ht hN hH ((box_iff hl).mp hk)
  next hk =>
    apply Finset.sum_eq_zero;intro a ha
    have h : ¬ Witness.Band H a k := fun he =>
      hk ((box_iff hl).mpr (he.1.trans (layer_nominal hH ha)))
    rw [Witness.assign,ite_eq_right h,smul_zero]

end HaefligerThurston.Prefix.Torus
