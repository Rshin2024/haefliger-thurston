import WeightedCEWindowOps

/-!
# Preservation of the exponent interval under a support split

The split fold, including its Koszul sign, commutes with the two
different upper masks exactly after the output mask is applied.
-/

namespace HaefligerThurston.WeightedCE.Grading
noncomputable section
open ExteriorAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {G : Grading L}
  {a b : ℤ} {n p q k : ℕ} {u v z : E L} {θ : L →ₗ[ℚ] L} {H F : E L →ₗ[ℚ] E L}

lemma Graded.outer (ht : G.Graded θ) (hz : z ∈ W (G.lower a) k) :
    outerMap θ z ∈ W (G.lower a) k :=
  map_mem _ (fun _ hx => ht.complement.lower hx) hz

lemma Graded.outer_cut (ht : G.Graded θ) (N : ℤ) (hz : z ∈ W (G.lower a) k) :
    G.cut N (outerMap θ z) = outerMap θ (G.cut N z) := by
  change G.cut N (ExteriorAlgebra.map (LinearMap.id - θ) z) =
    ExteriorAlgebra.map (LinearMap.id - θ) (G.cut N z)
  induction hz using W_induction with
  | scalar r => simp [cut]
  | add _ _ _ _ _ ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | cons _ x _ hx _ ih =>
    rw [map_mul,map_apply_ι,cut_mul,cut_single,ht.complement.comm N hx,ih,cut_mul,cut_single,
        map_mul,map_apply_ι]

namespace Window
variable (h : Window G a b n H) (ht : G.Graded θ) (hab : b ≤ a)

include h ht hab

lemma split_maps (hk : p+k ≤ n) (hz : z ∈ W (G.lower a) k)
    (hu : u ∈ W (G.lower a) p) (hv : v ∈ W (G.lower a) q) :
    splitRec θ H z u v ∈ W (G.lower b) (p+q+k+1) := by
  induction hz using W_induction generalizing p q u v with
  | scalar r =>
    rw [Algebra.algebraMap_eq_smul_one,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
      splitRec_one,show p+q+0+1=p+1+q by omega]
    exact Submodule.smul_mem _ _ (join_mem (h.maps _ (by omega) _ hu) (W_mono (lower_mono hab) hv))
  | add _ _ _ _ _ h1 h2 =>
    rw [map_add,LinearMap.add_apply,LinearMap.add_apply]
    exact Submodule.add_mem _ (h1 hk hu hv) (h2 hk hu hv)
  | cons k x _ hx _ ih =>
    rw [splitRec_cons]
    apply Submodule.add_mem
    · rw [show p+q+(k+1)+1=p+1+q+k+1 by omega]
      exact ih (p := p+1) (by omega) (snoc_mem hu (ht.lower hx)) (σ_mem hv)
    · rw [show p+q+(k+1)+1=p+(q+1)+k+1 by omega]
      exact ih (by omega) hu (snoc_mem hv (Submodule.sub_mem _ hx (ht.lower hx)))

lemma split_desc (hk : p+k ≤ n) (hz : z ∈ W (G.lower a) k)
    (hu : u ∈ W (G.lower a) p) (hv : v ∈ W (G.lower a) q) (w : ℤ) :
    G.cut (b+w) (splitRec θ H (G.cut (a+w) z) (G.cut (a+w) u) (G.cut (a+w) v)) =
    G.cut (b+w) (splitRec θ H z u v) := by
  induction hz using W_induction generalizing p q u v with
  | scalar r =>
    have e : G.cut (a+w) (algebraMap ℚ (E L) r) = algebraMap ℚ (E L) r := by simp [cut]
    rw [e,Algebra.algebraMap_eq_smul_one]
    simp only [map_smul,LinearMap.smul_apply,splitRec_one,cut_mul,h.desc p (by omega) _ hu,
      cut_comp (by omega : b+w ≤ a+w) (lower_pos hv)]
  | add _ _ _ _ _ h1 h2 =>
    simp only [map_add,LinearMap.add_apply,h1 hk hu hv,h2 hk hu hv]
  | cons k x z hx _ ih =>
    have i1 := ih (p := p+1) (by omega) (snoc_mem hu (ht.lower hx)) (σ_mem hv)
    have i2 := ih (by omega) hu (snoc_mem hv (Submodule.sub_mem _ hx (ht.lower hx)))
    rw [cut_mul,cut_single,ht.comm _ hx,cut_σ] at i1
    rw [cut_mul,cut_single,map_sub,ht.comm _ hx] at i2
    rw [cut_mul,cut_single,splitRec_cons,splitRec_cons,map_add,map_add,i1,i2]

theorem split : Window G a b n (splitH θ H) := by
  constructor
  · intro k hk z hz
    have e := h.split_maps ht hab (p := 0) (q := 0) (by omega) hz unit_mem unit_mem
    simp only [Nat.zero_add] at e
    exact e
  · intro k hk z hz w
    have e := h.split_desc ht hab (p := 0) (q := 0) (by omega) hz unit_mem unit_mem w
    rw [show G.cut (a+w) 1 = 1 from map_one (ExteriorAlgebra.map _)] at e
    exact e

theorem combined (g : Window G a b n F) : Window G a b n (combine θ H F) := by
  have left := h.split ht hab
  have right := g.sub left
  refine left.add ?_
  constructor
  · intro k hk z hz; exact right.maps k hk _ (ht.outer hz)
  · intro k hk z hz w
    simp only [LinearMap.comp_apply,← ht.outer_cut _ hz]
    exact right.desc k hk _ (ht.outer hz) w

end Window
end
end HaefligerThurston.WeightedCE.Grading
