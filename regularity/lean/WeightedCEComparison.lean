import WeightedCEGeometry
import WeightedCEOrdinary

/-!
# The two cutoff bounds with support constraints

This file combines the quantitative chart induction with the chart
and torus corollaries. The source and target supports are explicit
subspaces of one ambient graded Lie algebra. In the additive range
a single map yields the projected identity simultaneously in all
degrees. The other bound uses the low total part of each cycle.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open Grading ExteriorAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {G : Grading L}
  {I J : Submodule ℚ L} {k n : ℕ} {a b C U N : ℤ} {z : E L} {H : E L →ₗ[ℚ] E L}

namespace Grading

def Respects (G : Grading L) (I : Submodule ℚ L) : Prop :=
  ∀ x ∈ I, ∀ t : ℤ, G.coeff x t ∈ I

lemma Respects.mask (h : Respects G I) (N : ℤ) {x : L} (hx : x ∈ I) : G.mask N x ∈ I := by
  rw [Grading.mask,LinearMap.comp_apply,Finsupp.lsum_apply,Finsupp.sum]
  apply Submodule.sum_mem
  intro t _
  split
  · exact h x hx t
  · exact Submodule.zero_mem _

lemma Respects.cut (h : Respects G I) (N : ℤ) (hz : z ∈ W I k) : G.cut N z ∈ W I k :=
  map_mem _ (fun _ hx => h.mask N hx) hz

lemma Respects.low (h : Respects G I) (N : ℤ) (hz : z ∈ W I k) : G.low N z ∈ W I k := by
  suffices hh : ∀ t : ℤ, G.massFold N z t ∈ W I k from hh 0
  induction hz using W_induction with
  | scalar r =>
    intro t
    rw [massFold,CliffordAlgebra.foldr_algebraMap,Pi.smul_apply]
    apply Submodule.smul_mem
    split
    · exact unit_mem
    · exact Submodule.zero_mem _
  | add _ _ _ _ _ ha hb =>
    intro t; rw [map_add,Pi.add_apply]; exact Submodule.add_mem _ (ha t) (hb t)
  | cons _ x w hx _ ih =>
    intro t
    have e : G.massFold N (ι ℚ x * w) = G.increment x (G.massFold N w) := by
      unfold massFold; rw [CliffordAlgebra.foldr_mul,CliffordAlgebra.foldr_ι]
    rw [e,G.increment_apply]
    exact Submodule.sum_mem _ (fun i _ => cons_mem (h x hx i) (ih _))

def interval (G : Grading L) (I : Submodule ℚ L) (a N : ℤ) (k : ℕ) :=
  G.band a N k ⊓ W I k

lemma interval_bd (hi : Stable I) (h : Respects G I) (ha : 0 ≤ a)
    (hz : z ∈ G.interval I a N (k+1)) : G.bd N z ∈ G.interval I a N k := by
  have e := bd_mem ha hz.1
  rw [Nat.add_sub_cancel] at e
  exact ⟨e,h.cut N (d_mem hi hz.2)⟩

lemma interval_projection (ij : I ≤ J) (h : Respects G J) (hab : b ≤ a)
    (hz : z ∈ G.interval I a N k) : G.cut U z ∈ G.interval J b U k :=
  ⟨band_image hab U hz.1,h.cut U (W_mono ij hz.2)⟩

namespace Window

variable (w : Window G (C*b) b n H) (hc : ContractsOn I J n H)
    (hC : 1 ≤ C) (hb : 1 ≤ b) (ha : C*b ≤ a) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hz : z ∈ G.interval I a N k) (hj : Respects G J)

include w hc hC hb ha hk hkn hz hj

lemma additive (hN : U+(C-1)*b ≤ N) :
    G.cut U (H z) ∈ G.interval J b U (k+1) ∧
    G.bd U (G.cut U (H z)) + G.cut U (H (G.bd N z)) = G.cut U z := by
  have m := pos_mono ha (band_pos hz.1)
  have y := lower_pos (w.maps k hkn _ (pos_lower m))
  obtain ⟨e,q⟩ := hc k hk hkn _ hz.2
  refine ⟨⟨Submodule.mem_map.mpr ⟨_,y,rfl⟩,hj.cut _ q⟩,?_⟩
  have a0 := (mul_nonneg (by omega : 0 ≤ C) (by omega : 0 ≤ b)).trans ha
  have d0 := d_pos a0 (band_pos hz.1)
  have d1 := pos_lower (pos_mono ha d0)
  have d2 := cut_lower N d1
  have u : C*b+(U-b) ≤ N := by rw [sub_mul,one_mul] at hN; omega
  have r := w.desc (k-1) (by omega) _ d2 (U-b)
  rw [show b+(U-b)=U by omega,cut_comp u d0] at r
  have r' := w.desc (k-1) (by omega) _ d1 (U-b)
  rw [show b+(U-b)=U by omega] at r'
  change G.cut U (d (G.cut U (H z))) + G.cut U (H (G.cut N (d z))) = _
  rw [cut_d U (by omega) y,← r,r',← map_add,e]

lemma both (hi : Respects G I) (hN : (k : ℤ)*(U-1) < N ∨ U+(C-1)*b ≤ N)
    (cy : G.bd N z = 0) :
    ∃ y ∈ G.interval J b U (k+1), G.bd U y = G.cut U z := by
  rcases hN with low|high
  · have h0 := (mul_nonneg (by omega : 0 ≤ C) (by omega : 0 ≤ b)).trans ha
    have x := band_pos hz.1
    have m := pos_mono ha (low_pos N x)
    have y := lower_pos (w.maps k hkn _ (pos_lower m))
    obtain ⟨e,q⟩ := hc k hk hkn _ (hi.low N hz.2)
    rw [lift_low h0 x cy,map_zero,add_zero] at e
    refine ⟨G.cut U (H (G.low N z)),⟨Submodule.mem_map.mpr ⟨_,y,rfl⟩,hj.cut _ q⟩,?_⟩
    rw [bd,LinearMap.comp_apply,cut_d U (by omega) y,e,cut_low low x]
  · obtain ⟨q,e⟩ := w.additive hc hC hb ha hk hkn hz hj high
    rw [cy,map_zero,map_zero,add_zero] at e
    exact ⟨_,q,e⟩

end Window
end Grading

theorem UniformLocal.comparison (loc : UniformLocal G I J n) (hi : Respects G I) (hj : Respects G J) :
    ∃ K : ℤ, 1 ≤ K ∧ ∀ b : ℤ, 1 ≤ b → ∀ a N U : ℤ, (K+1)*b ≤ a →
      ∀ k : ℕ, 1 ≤ k → k ≤ n → ((k : ℤ)*(U-1)<N ∨ U+K*b ≤ N) →
      ∀ z ∈ G.interval I a N k, G.bd N z = 0 →
        ∃ y ∈ G.interval J b U (k+1), G.bd U y = G.cut U z := by
  obtain ⟨C,hC,f⟩ := loc
  refine ⟨C,hC,?_⟩
  intro b hb a N U ha k hk hkn hN z hz cy
  obtain ⟨H,_,hc,w⟩ := f b hb
  have m := mul_le_mul_of_nonneg_right (by omega : C ≤ C+1) (by omega : 0 ≤ b)
  have r := mul_le_mul_of_nonneg_right (by omega : C-1 ≤ C) (by omega : 0 ≤ b)
  exact w.both hc hC hb (m.trans ha) hk hkn hz hj hi (by omega) cy

namespace Geometry
variable {X ι : Type} [PseudoMetricSpace X] [Fintype ι] [DecidableEq ι] {δ : ℝ}
    (D : Geometry G X ι δ n)

include D in
theorem both_cutoffs :
    ∃ K : ℤ, 1 ≤ K ∧ ∀ b : ℤ, 1 ≤ b → ∀ a N U : ℤ, (K+1)*b ≤ a →
      ∀ k : ℕ, 1 ≤ k → k ≤ n → ((k : ℤ)*(U-1)<N ∨ U+K*b ≤ N) →
      ∀ z ∈ G.band a N k, G.bd N z = 0 →
        ∃ y ∈ G.band b U (k+1), G.bd U y = G.cut U z := by
  obtain ⟨C,hC,f⟩ := D.contraction
  refine ⟨C,hC,?_⟩
  intro b hb a N U ha k hk hkn hN z hz cy
  obtain ⟨H,hc,w⟩ := f b hb
  have m := mul_le_mul_of_nonneg_right (by omega : C ≤ C+1) (by omega : 0 ≤ b)
  have r := mul_le_mul_of_nonneg_right (by omega : C-1 ≤ C) (by omega : 0 ≤ b)
  have top : Respects G ⊤ := fun _ _ _ => Submodule.mem_top
  obtain ⟨y,hy,e⟩ := w.both (U := U) hc hC hb (m.trans ha) hk hkn
    (show z ∈ G.interval ⊤ a N k from ⟨hz,pos_degree (band_pos hz)⟩) top top (by omega) cy
  exact ⟨y,hy.1,e⟩

end Geometry
end
end HaefligerThurston.WeightedCE
