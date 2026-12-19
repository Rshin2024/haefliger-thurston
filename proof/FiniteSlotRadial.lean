import FiniteSlotLocalStep

/-!
# Compressing into an arbitrary convex open set while fixing a prescribed compact set
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Local
open Rapid Set Metric Filter Topology
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V U K W : Set E} {g : Diff E} {c : E} {r : ℝ}

lemma toward (hc : c ∈ U) (hu : Convex ℝ U) {z : E} (hz : z ∈ U)
    (hr : r ∈ Icc (0:ℝ) 1) : z + r • (c-z) ∈ U := by
  rw [show z + r • (c-z) = (1-r) • z + r • c by module]
  exact hu hz hc (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel _ _)

lemma enter (hu : IsOpen U) (hc : c ∈ U) (hW : Bornology.IsBounded W)
    (hw : MapsTo (Rapid.act g) W W) (he : MapsTo (Rapid.act g) U U)
    (hr : 0 < r) (hl : r < 1)
    (h : ∀ z ∈ W, z ∉ U → dist (g • z) c ≤ r * dist z c) :
    ∃ m : ℕ, MapsTo (Rapid.act (g^m)) W U := by
  obtain ⟨ε,hε,hB⟩ := Metric.mem_nhds_iff.mp (hu.mem_nhds hc)
  obtain ⟨R,hR⟩ := hW.subset_closedBall c
  have ht : Tendsto (fun m : ℕ => r^m * R) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hl).mul_const R
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  have hs (z) (hz : z ∈ W) (k : ℕ) :
      g^k • z ∈ U ∨ g^k • z ∈ W ∧ dist (g^k • z) c ≤ r^k * R := by
    induction k with
    | zero => rw [pow_zero,one_smul,pow_zero,one_mul];exact Or.inr ⟨hz,mem_closedBall.mp (hR hz)⟩
    | succ k ih =>
      rw [pow_succ',mul_smul]
      by_cases e : g^k • z ∈ U
      · exact Or.inl (he e)
      obtain ⟨hx,hy⟩ := ih.resolve_left e
      exact Or.inr ⟨hw hx,(h _ hx e).trans (by rw [pow_succ',mul_assoc]; exact mul_le_mul_of_nonneg_left hy hr.le)⟩
  refine ⟨m,?_⟩
  intro z hz
  exact (hs z hz m).elim id (fun e => hB (mem_ball.mpr (e.2.trans_lt hm)))

variable [FiniteDimensional ℝ E]

theorem squeeze (hv : IsOpen V) (cv : Convex ℝ V) (hu : IsOpen U) (cu : Convex ℝ U)
    (he : U ⊆ V) (hne : U.Nonempty) (hk : IsCompact K) (k : K ⊆ U)
    (hw : IsCompact W) (e : W ⊆ V) :
    ∃ g : Diff E, Local V g ∧ (∀ z ∈ K, g • z = z) ∧ MapsTo (Rapid.act g) W U := by
  obtain ⟨c,hc⟩ := hne
  obtain ⟨B,_,cb,bc,be,bs⟩ := polytope (hw.insert c) hv cv (insert_subset (he hc) e)
  have wb : W ⊆ B := (subset_insert c W).trans be
  have cc : c ∈ B := be (mem_insert ..)
  obtain ⟨Z,hz,_,zc,ze,zs⟩ := polytope bc hv cv bs
  obtain ⟨χ,dχ,rχ,onB,offZ⟩ := cutoff bc.isClosed hz ze
  obtain ⟨ψ,dψ,rψ,onK,offU⟩ := cutoff hk.isClosed hu k
  let u := fun z => (χ z * (1-ψ z)) • (c-z)
  have du : ContDiff ℝ ∞ u :=
    (dχ.mul (contDiff_const.sub dψ)).smul (contDiff_const.sub contDiff_id)
  have su (z) (h : z ∉ closure Z) : u z = 0 := by
    simp only [u,offZ z (fun e => h (subset_closure e)),zero_mul,zero_smul]
  obtain ⟨δ,g,hd,dl,hg,q⟩ := step du zc zs su
  have kg (z) (h : z ∈ K) : g • z = z := by
    rw [q]
    simp only [u,onK z h,sub_self,mul_zero,zero_smul,smul_zero,add_zero]
  have mv {T : Set E} (ht : Convex ℝ T) (ct : c ∈ T) : MapsTo (Rapid.act g) T T := by
    intro z h
    change g • z ∈ T
    rw [q]
    unfold u
    rw [smul_smul]
    apply toward ct ht h
    have ha : 0 ≤ 1 - ψ z := sub_nonneg.mpr (rψ z).2
    have hb := mul_nonneg (rχ z).1 ha
    refine ⟨mul_nonneg hd.le hb,?_⟩
    exact (mul_le_of_le_one_left hb dl.le).trans
      ((mul_le_of_le_one_left ha (rχ z).2).trans (sub_le_self _ (rψ z).1))
  have small (z) (h : z ∈ B) (out : z ∉ U) : dist (g • z) c ≤ (1-δ) * dist z c := by
    rw [q,dist_eq_norm,dist_eq_norm]
    simp only [u,onB z (subset_closure h),offU z out,sub_zero,one_mul,one_smul]
    rw [show z + δ • (c-z) - c = (1-δ) • (z-c) by module,norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr dl.le)]
  obtain ⟨m,hm⟩ := enter hu hc (bc.isBounded.subset subset_closure) (mv cb cc) (mv cu hc)
    (sub_pos.mpr dl) (sub_lt_self _ hd) small
  exact ⟨_,hg.power m,fun z h => pow_same _ (kg z h),fun _ h => hm (wb h)⟩

end HaefligerThurston.FiniteSlot.Local
