import SharpClass

/-! Truncated degree-two comparison, separating total weights. -/
namespace HaefligerThurston.Sharp
noncomputable section
open HaefligerThurston.WeightedCE HaefligerThurston.WeightedCE.Grading
open ExteriorAlgebra

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {G : Grading L} {D : Grading M}
  {J A : Type} [Fintype J] [DecidableEq J] [CommRing A] [Algebra ℚ A]
  {C : Chart J A} {S T U V : Submodule ℚ (J → A)}
  {a q N R : ℕ} {t : ℤ} {z : E L}

lemma empty_pair (ht : t < 2*(a:ℤ)) (hz : z ∈ G.part a 2 t) : z = 0 := by
  refine part_eq (LinearMap.id : E L →ₗ[ℚ] E L) 0 hz ?_
  intro xs h l e
  obtain ⟨x,y,rfl⟩ := List.length_eq_two.mp l
  simp only [mass_cons,mass_nil,add_zero] at e
  have hx := h x (by simp)
  have hy := h y (by simp)
  omega

lemma at_mass (m : ℤ) (hz : z ∈ G.pos a 2) : G.low (m+1) z - G.low m z ∈ G.part a 2 m := by
  refine pos_map (G.low (m+1)-G.low m) hz ?_
  intro t w hw
  rw [LinearMap.sub_apply, low_part _ hw, low_part _ hw]
  split_ifs with a b
  · rw [sub_self];exact Submodule.zero_mem _
  · rw [sub_zero]; rwa [show m=t from by omega]
  · omega
  · rw [sub_self];exact Submodule.zero_mem _

lemma low_closed (hz : z ∈ G.pos a 2) (hc : G.bd N z = 0) (hm : t ≤ N) :
    d (G.low t z) = 0 := by
  apply lift_low (by omega) hz
  change G.cut t (d z) = 0
  rw [← cut_comp hm (d_pos (by omega) hz)]
  change G.cut t (G.bd N z) = 0
  rw [hc,map_zero]

namespace Inclusion
variable [Nontrivial J] {F : GradedMap G D} {P : Current D (vfBracket C) S}
    (H : Inclusion F P T V U a)
include H

lemma closed (ha : 2*q ≤ a) (R : ℕ) (hz : z ∈ G.part a 2 t)
    (hc : d z = 0) : D.classOf q R (F.chain z) = 0 := by
  rcases lt_or_ge t (2*(a:ℤ)) with ht | ht
  · rw [empty_pair ht hz,map_zero,map_zero]
  obtain ⟨f,Y,hY,eq,h⟩ := H.evaluate ha ht R hz
  have e : d (F.chain z) = F.chain (d z) := F.lie.chain (pos_degree (part_pos hz))
  rw [e,hc,map_zero,eq_comm,ι_eq_zero_iff] at eq
  rw [h,H.faithful _ _ hY eq,map_zero]

lemma below (ha : 2*q ≤ a) (R : ℕ) (hz : z ∈ G.pos a 2) (hc : G.bd N z = 0)
    (i : ℕ) (hi : i ≤ N) : D.classOf q R (F.chain (G.low i z)) = 0 := by
  induction i with
  | zero =>
    have e : G.low 0 z = 0 := by
      refine pos_eq (G.low 0) 0 hz ?_
      intro t v hv
      rw [low_part _ hv,LinearMap.zero_apply]
      split
      · exact empty_pair (by omega) hv
      · rfl
    rw [Nat.cast_zero,e,map_zero,map_zero]
  | succ i ih =>
    have h0 : d (G.low ((i:ℤ)+1) z - G.low i z) = 0 := by
      rw [map_sub,low_closed hz hc (by omega : (i:ℤ)+1 ≤ N),
          low_closed hz hc (by omega : (i:ℤ) ≤ N),sub_zero]
    have e := H.closed ha R (at_mass i hz) h0
    rw [map_sub,map_sub,ih (by omega),sub_zero] at e
    simpa only [Nat.cast_succ] using e

/-- The lower threshold a = 2q and the sharp upper cutoff. No
assumption of a weighted contraction, quasi-isomorphism or vanishing. -/
theorem degree_two (ha : 2*q ≤ a) (hr : R+q ≤ max N (2*a))
    (hz : z ∈ G.band a N 2) (hc : G.bd N z = 0) :
    ∃ y ∈ D.band q R 3, D.bd R y = D.cut R (F.chain z) := by
  have z' := band_pos hz
  have eq : D.classOf q R (F.chain z) = D.classOf q R (F.chain (G.low N z)) := by
    refine pos_eq (D.classOf q R ∘ₗ F.chain) (D.classOf q R ∘ₗ F.chain ∘ₗ G.low N) z' ?_
    intro t w hw
    simp only [LinearMap.comp_apply,low_part N hw]
    split
    · rfl
    · rw [map_zero,map_zero,H.high ha hr (by omega) hw]
  rw [H.below ha R z' hc N le_rfl] at eq
  exact Submodule.mem_map.mp (classOf_zero.mp eq)

end Inclusion
end
end HaefligerThurston.Sharp
