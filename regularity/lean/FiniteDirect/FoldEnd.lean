import FiniteDirect.Order
import FiniteDirect.FoldEndDerivative

/-! A slab with only one constrained end retracts, for each finite
family of simplices, into its common horizontal neighborhood. The cap
and cutoff are smooth, so the resulting motion has the required finite order. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Box.Slab
open Fold Filter Set FiniteOrderTools Strip
open scoped Topology ContDiff unitInterval

variable {n : ℕ} (D : Slab n) {a b δ : ℝ} {L H : Prop}
    (C : Cap a b δ L H) (c : ℝ)

omit [FiniteDirect.Regularity] in
lemma compress_other {j : Fin n} (hj : j ≠ D.r) (x : E n) (t : ℝ) :
    D.compress C c t x j = x j := D.along_other _ _ hj

omit [FiniteDirect.Regularity] in
lemma compress_self (x : E n) (t : ℝ) :
    D.compress C c t x D.r = x D.r + t*c*D.gate δ x * (C.f (x D.r) - x D.r) :=
  D.along_self _ _

omit [FiniteDirect.Regularity] in
lemma compress_mem (hc : c ∈ Ico (0:ℝ) 1) (t : I) {x : E n} (hx : x ∈ D.body a b) :
    D.compress C c t.val x ∈ D.body a b := by
  refine ⟨fun j hj => ?_,?_⟩
  · rw [D.compress_other C c hj]
    exact hx.1 _ hj
  rw [compress_self]
  have hf := C.maps hx.2
  let v := t.val*c*D.gate δ x
  have hv := D.factor c hc δ t x
  have h₁ : 0 ≤ v := hv.1
  have h₂ : 0 ≤ 1-v := sub_nonneg.mpr hv.2.le
  change a ≤ x D.r + v * (C.f (x D.r) - x D.r) ∧
    x D.r + v * (C.f (x D.r) - x D.r) ≤ b
  constructor
  · linarith [mul_le_mul_of_nonneg_left hf.1 h₁,mul_le_mul_of_nonneg_left hx.2.1 h₂]
  linarith [mul_le_mul_of_nonneg_left hf.2 h₁,mul_le_mul_of_nonneg_left hx.2.2 h₂]

omit [FiniteDirect.Regularity] in
lemma compress_fixed (hδ : 0 < δ) {x : E n} (hx : x ∈ (D.region a b L H ∅).B) :
    ∀ᶠ y in 𝓝 x, ∀ t : I, D.compress C c t.val y = y := by
  rcases hx.2 with hs|he
  · filter_upwards [D.gate_side hδ hs] with y hy
    intro t
    rw [compress,delta,hy,mul_zero,zero_mul,zero_smul,add_zero]
  have hz : (L ∧ x D.r = a) ∨ (H ∧ x D.r = b) :=
    he.elim Or.inl fun e => Or.inr (e.resolve_right (Finset.notMem_empty _))
  filter_upwards [((PiLp.continuous_apply 2 _ D.r).tendsto x).eventually
    (C.fixed _ hz)] with y hy
  intro t
  change C.f (y D.r) = y D.r at hy
  rw [compress,delta,hy,sub_self,mul_zero,zero_smul,add_zero]

def motion (hc : c ∈ Ico (0:ℝ) 1) (hδ : 0 < δ) : Move (D.region a b L H ∅) where
  f := D.compress C c
  smooth := (D.compress_smooth C c).of_le (by simp)
  start x := by rw [compress,delta,zero_mul,zero_mul,zero_mul,zero_smul,add_zero]
  maps t _ hx := D.compress_mem C c hc t hx
  fixed _ hx := D.compress_fixed C c hδ hx
  invert t x _ := D.compress_invert C c hc t x

omit [FiniteDirect.Regularity] in
private lemma choose_amount (hab : a < b) (hp : 0 < δ) :
    ∃ c : ℝ, c ∈ Ico (0:ℝ) 1 ∧ (1-c)*(b-a) < δ/2 := by
  let t := min (1/2 : ℝ) (δ/(4*(b-a)))
  have h : 0 < t := lt_min (by norm_num) (div_pos hp (mul_pos (by norm_num) (sub_pos.mpr hab)))
  have hs : t ≤ δ/(4*(b-a)) := min_le_right _ _
  have hh : t ≤ (1/2:ℝ) := min_le_left _ _
  refine ⟨1-t,⟨by linarith,by linarith⟩,?_⟩
  linarith [(le_div_iff₀ (show 0 < 4*(b-a) by linarith)).mp hs]

/-- Either free end suffices. The cutoff in the other coordinates
is constant under the compression, and takes value one outside their collars. -/
theorem end_acyclic (hab : a < b) (L H : Prop) (hone : (L ∧ ¬ H) ∨ (¬ L ∧ H)) (N : ℕ) :
    Acyclic (obj (D.region a b L H ∅)) N := by
  apply acyclic_by_move (R := D.region a b L H ∅) (D.compact a b) (fun _ h => h.1)
  intro U ho hB
  obtain ⟨δ,hδ,hD⟩ := D.margin ho hB
  obtain ⟨F⟩ := Cap.obtain_cap hab hδ hone
  obtain ⟨t,ht,he⟩ := choose_amount hab hδ
  refine ⟨D.motion F t ht hδ,?_⟩
  intro x hx
  change x ∈ D.body a b at hx
  change D.compress F t 1 x ∈ U
  by_contra h
  have hd := hD _ (D.compress_mem F t ht 1 hx) h
  have hg : D.gate δ x = 1 :=
    (D.gate_eq δ (fun _ hj => (D.compress_other F t hj x 1).symm)).trans (D.gate_deep hδ hd)
  rcases F.damp ht.1 ht.2 he hδ hx.2 with hl|hr
  · have hc := hd.2.1 hl.1
    change a+δ < (D.compress F t 1 x) D.r at hc
    rw [compress_self,hg,one_mul,mul_one] at hc
    exact hl.2.not_ge hc.le
  have hc := hd.2.2 hr.1
  change (D.compress F t 1 x) D.r < b-δ at hc
  rw [compress_self,hg,one_mul,mul_one] at hc
  exact hr.2.not_ge hc.le

end FiniteTransport.Box.Slab
