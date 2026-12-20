import FirstOrder.APackedDef
import FirstOrder.AGlue

/-! # A disjoint union of chart transports is a joint transport -/
noncomputable section
namespace HTFirst.A
open FiniteTransport Filter Metric
open scoped Topology

variable {n k : ℕ} {I T : Type}

def placed (L : Place n I T) (x : Arr n (I × T) k) (i : I) (t : T) : Data n k :=
  fun a b y => L.chart i t ((x.val (i,t)).val (rho a) (rho b) ((L.chart i t).symm y))

theorem chart_off (L : Place n I T) (x : Arr n (I × T) k)
    (hf : ∀ z, Fit (L.P z) (x.val z)) (i : I) (t : T)
    (a b : Δ k) (y : E n) (hy : y ∉ L.ball i t) :
    L.chart i t ((x.val (i,t)).val (rho a) (rho b) ((L.chart i t).symm y)) = y := by
  obtain ⟨F,hF⟩ := scaled (hf (i,t)) (L.c i t) (L.l i t) (L.hl i t)
  exact sub_eq_zero.mp (((hF.value a b y).symm).trans (hF.off ((a.val,b.val),y) hy))

theorem placed_comp (L : Place n I T) (x : Arr n (I × T) k) (i : I) (t : T)
    (a b c : Δ k) (y : E n) :
    placed L x i t b c (placed L x i t a b y) = placed L x i t a c y := by
  simp only [placed,Equiv.symm_apply_apply,(x.val (i,t)).property.composition]

theorem placed_id (L : Place n I T) (x : Arr n (I × T) k) (i : I) (t : T)
    (a : Δ k) (y : E n) : placed L x i t a a y = y := by
  simp only [placed,(x.val (i,t)).property.identity,Equiv.apply_symm_apply]

theorem placed_mem (L : Place n I T) (x : Arr n (I × T) k)
    (hf : ∀ z, Fit (L.P z) (x.val z)) (i : I) (t : T)
    (a b : Δ k) (y : E n) (hy : y ∈ L.ball i t) :
    placed L x i t a b y ∈ L.ball i t := by
  by_contra h
  have he : placed L x i t b a (placed L x i t a b y) = placed L x i t a b y :=
    chart_off L x hf i t b a _ h
  rw [placed_comp, placed_id] at he
  exact h (he ▸ hy)

def fromDisp (F : Joint n k → E n) : Data n k :=
  fun a b y => F ((a.val,b.val),y) + y

namespace Glued

variable {L : Place n I T} {x : Arr n (I × T) k} {i : I} {F : Joint n k → E n}

theorem fromDisp_on (hF : Glued L x i F) (t : T) (ha : L.active i t)
    (a b : Δ k) (y : E n) (hy : y ∈ L.ball i t) :
    fromDisp F a b y = placed L x i t a b y := by
  rw [fromDisp,hF.value t ha a b y hy,sub_add_cancel]
  rfl

theorem fromDisp_off (hF : Glued L x i F) (a b : Δ k) (y : E n)
    (hy : ∀ t, L.active i t → y ∉ L.ball i t) : fromDisp F a b y = y := by
  rw [fromDisp,hF.off ((a.val,b.val),y) hy,zero_add]

theorem valid (hF : Glued L x i F) (hf : ∀ z, Fit (L.P z) (x.val z)) : Valid (fromDisp F) := by
  constructor
  · intro a y
    by_cases h : ∃ t, L.active i t ∧ y ∈ L.ball i t
    · obtain ⟨t, ht, hy⟩ := h
      rw [hF.fromDisp_on t ht a a y hy, placed_id]
    · exact hF.fromDisp_off a a y fun t ht hy => h ⟨t,ht,hy⟩
  · intro a b c y
    by_cases h : ∃ t, L.active i t ∧ y ∈ L.ball i t
    · obtain ⟨t, ht, hy⟩ := h
      rw [hF.fromDisp_on t ht a b y hy,
        hF.fromDisp_on t ht b c _ (placed_mem L x hf i t a b y hy),
        placed_comp, hF.fromDisp_on t ht a c y hy]
    · have he (s u : Δ k) := hF.fromDisp_off s u y fun t ht hy => h ⟨t,ht,hy⟩
      rw [he,he,he]
  · obtain ⟨R,hR⟩ := L.bdd i
    refine ⟨R, ?_⟩
    intro a b y hy
    apply hF.fromDisp_off
    intro t ht hyt
    have hd := mem_closedBall.mp hyt
    rw [dist_eq_norm] at hd
    exact hy.not_ge (calc
      ‖y‖ = ‖L.c i t + (y - L.c i t)‖ := by rw [add_sub_cancel]
      _ ≤ ‖L.c i t‖ + ‖y - L.c i t‖ := norm_add_le _ _
      _ ≤ ‖L.c i t‖ + L.l i t * L.P (i,t) := add_le_add_right hd _
      _ ≤ R := hR t ht)
  · intro a b y
    let r : Parameters k × Parameters k × E n → Joint n k := fun z => ((z.1,z.2.1),z.2.2)
    have hr : ContDiff ℝ 1 r := (contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd
    exact ⟨Set.univ, univ_mem, fun z => F (r z) + z.2.2,
      ((hF.smooth.comp hr).add contDiff_snd.snd).contDiffOn,fun _ _ _ _ => rfl⟩

end Glued
end HTFirst.A
