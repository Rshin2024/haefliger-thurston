import WeightedCEWindowAtlas

/-!
# The partition and cycle repair respect exponent cutoffs
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open Grading ExteriorAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {G : Grading L}
  {a b c : ℤ} {n p : ℕ} {H F : E L →ₗ[ℚ] E L} {z : E L}

namespace Partition
variable {J : Type} [Fintype J] [DecidableEq J] {P : Partition J L}
  (gp : ∀ i, G.Graded (P.θ i))

include gp

lemma piece_lower (K : Finset J) (hz : z ∈ W (G.lower a) p) :
    P.piece K z ∈ W (G.lower a) p :=
  (P.piece_control K hz (fun _ => True)
    (fun i _ _ hx => (gp i).lower hx) (fun _ h => (h trivial).elim)).1

lemma collect_cut (K A : Finset J) (hz : z ∈ W (G.lower a) p) (N : ℤ) :
    P.collect K (G.cut N z) A = G.cut N (P.collect K z A) := by
  induction hz using W_induction generalizing A with
  | scalar r =>
    have e : G.cut N (algebraMap ℚ (E L) r) = algebraMap ℚ (E L) r := by simp [cut]
    rw [e,P.collect_scalar]
    split
    · exact e.symm
    · exact (map_zero _).symm
  | add _ _ _ _ _ ha hb =>
    rw [map_add,map_add,Pi.add_apply,ha,hb,map_add,Pi.add_apply,map_add]
  | cons _ x _ hx _ ih =>
    rw [cut_mul,cut_single,P.collect_cons,P.collect_cons,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [ih,cut_mul,cut_single,(gp i).comm _ hx]

lemma piece_cut (K : Finset J) (hz : z ∈ W (G.lower a) p) (N : ℤ) :
    P.piece K (G.cut N z) = G.cut N (P.piece K z) :=
  collect_cut gp _ _ hz N

end Partition

def repair (H : E L →ₗ[ℚ] E L) := LinearMap.id - H ∘ₗ d

lemma repair_apply (H : E L →ₗ[ℚ] E L) (z : E L) : repair H z = z - H (d z) := rfl

namespace Grading.Window
variable (h : Window G a b p H) (ha : 0 ≤ a) (hab : b ≤ a)
include h ha hab

lemma repair_maps (hz : z ∈ W (G.lower a) (p+1)) :
    repair H z ∈ W (G.lower b) (p+1) := by
  have e : d z ∈ W (G.lower a) p := by
    have q := pos_lower (d_pos ha (lower_pos hz))
    rwa [Nat.add_sub_cancel] at q
  exact Submodule.sub_mem _ (W_mono (lower_mono hab) hz) (h.maps p le_rfl _ e)

lemma repair_desc (hz : z ∈ W (G.lower a) (p+1)) (w : ℤ) :
    G.cut (b+w) (repair H (G.cut (a+w) z)) = G.cut (b+w) (repair H z) := by
  have e : d z ∈ W (G.lower a) p := by
    have q := pos_lower (d_pos ha (lower_pos hz))
    rwa [Nat.add_sub_cancel] at q
  have e' : d (G.cut (a+w) z) ∈ W (G.lower a) p := by
    have q := pos_lower (d_pos ha (cut_pos (a+w) (lower_pos hz)))
    rwa [Nat.add_sub_cancel] at q
  rw [repair_apply,repair_apply,map_sub,map_sub,
    cut_comp (by omega : b+w ≤ a+w) (lower_pos hz),
    ← h.desc p le_rfl _ e' w,cut_d (a+w) ha (lower_pos hz),h.desc p le_rfl _ e w]

lemma next_desc (f : Window G b c n F) (hp : p+1 ≤ n)
    (hz : z ∈ W (G.lower a) (p+1)) (w : ℤ) :
    G.cut (c+w) (F (repair H (G.cut (a+w) z))) = G.cut (c+w) (F (repair H z)) := by
  rw [← f.desc _ hp _ (h.repair_maps ha hab (cut_lower (a+w) hz)) w,
      h.repair_desc ha hab hz w,f.desc _ hp _ (h.repair_maps ha hab hz)]

end Grading.Window
end
end HaefligerThurston.WeightedCE
