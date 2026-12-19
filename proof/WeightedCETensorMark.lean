import WeightedCERetraction
import WeightedCEMarked

/-!
# Antisymmetrization retains a distinguished high tensor slot

On the tensor side the mark can be in any position. Projection
moves it to the front only after passing to the exterior algebra.
-/

namespace HaefligerThurston.WeightedCE.Tensor
noncomputable section
open ExteriorAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℚ L]
    {I J : Submodule ℚ L} {p : ℕ} {x : L} {t : T L} {v : E L}

def high (J I : Submodule ℚ L) : ℕ → Submodule ℚ (T L)
  | 0 => J.map letter
  | p+1 => J.map letter * power I (p+1) ⊔ I.map letter * high J I p

lemma high_first (hx : x ∈ J) (ht : t ∈ power I p) : letter x * t ∈ high J I p := by
  have h : letter x ∈ J.map letter := Submodule.mem_map.mpr ⟨_,hx,rfl⟩
  cases p with
  | zero =>
    have e := Submodule.mul_mem_mul h ht
    rwa [power,pow_zero,mul_one] at e
  | succ p => exact Submodule.mem_sup_left (Submodule.mul_mem_mul h ht)

lemma high_later (hx : x ∈ I) (ht : t ∈ high J I p) : letter x * t ∈ high J I (p+1) :=
  Submodule.mem_sup_right (Submodule.mul_mem_mul (Submodule.mem_map.mpr ⟨x,hx,rfl⟩) ht)

lemma ins_high (hx : x ∈ J) (ht : t ∈ power I p) : ins x t ∈ high J I p := by
  induction ht using power_induction with
  | scalar r =>
    rw [ins_scalar,high]
    exact Submodule.smul_mem _ r (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)
  | add _ _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | cons _ _ _ hy hw ih =>
    rw [ins_cons]
    exact Submodule.sub_mem _ (high_first hx (tensor_cons hy hw)) (high_later hy ih)

theorem section_high (hv : v ∈ markedIn J I p) : sectionAt (p+1) v ∈ high J I p := by
  refine Submodule.mul_induction_on hv ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩ w hw
    rw [sectionAt,LinearMap.smul_apply,alt_cons]
    exact Submodule.smul_mem _ _ (ins_high hx (alt_mem hw))
  · intro _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb

theorem project_high (ht : t ∈ high J I p) : project t ∈ markedIn J I p := by
  induction p generalizing t with
  | zero =>
    rw [high] at ht
    obtain ⟨x,hx,rfl⟩ := ht
    rw [project_letter,markedIn,W_zero,mul_one]
    exact Submodule.mem_map.mpr ⟨_,hx,rfl⟩
  | succ p ih =>
    rw [high] at ht
    obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp ht
    rw [map_add]
    apply Submodule.add_mem
    · refine Submodule.mul_induction_on ha ?_ ?_
      · rintro _ ⟨x,hx,rfl⟩ z hz
        rw [map_mul,project_letter]
        exact markIn hx (project_mem hz)
      · intro _ _ h1 h2; rw [map_add]; exact Submodule.add_mem _ h1 h2
    · refine Submodule.mul_induction_on hb ?_ ?_
      · rintro _ ⟨x,hx,rfl⟩ z hz
        rw [map_mul,project_letter]
        exact prefix_markIn hx (ih hz)
      · intro _ _ h1 h2; rw [map_add]; exact Submodule.add_mem _ h1 h2

end
end HaefligerThurston.WeightedCE.Tensor
