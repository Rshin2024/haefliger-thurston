import WeightedCELeading

/-!
# The differential on separated supports

For u all inner and v with a marked outer slot, the remainder
d(uv) − d(u)v loses no inner slot.  It is zero if v has only that
marked slot.  No decomposition of a general element into basis vectors
is used.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open ExteriorAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℚ L]
variable {I J O : Submodule ℚ L} {p q j k : ℕ} {u v z : E L} {x : L}

def Distant (I O : Submodule ℚ L) := ∀ x ∈ I, ∀ y ∈ O, ⁅x,y⁆ = 0

lemma sep_left (hu : u ∈ W I p) {r : ℕ} (hz : z ∈ sep I O r q) :
    u*z ∈ sep I O (p+r) q := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro w hw a ha; rw [← mul_assoc]; exact Submodule.mul_mem_mul (join_mem hu hw) ha
  · intro _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb

lemma sep_cons (hx : x ∈ I) (hz : z ∈ sep I O p q) : ι ℚ x * z ∈ sep I O (p+1) q := by
  rw [Nat.add_comm]; exact sep_left (single_mem hx) hz

lemma act_outer_only (h : Distant I O) (hx : x ∈ I) (hv : v ∈ marked O 0) : act x v = 0 := by
  rw [marked_zero,W_one] at hv
  obtain ⟨y,hy,rfl⟩ := hv
  rw [act_single,h x hx y hy,map_zero]

lemma act_outer_sep (h : Distant I O) (hI : Stable I) (hx : x ∈ I)
    (hv : v ∈ marked O (q+1)) : act x v ∈ sep I O 1 q := by
  refine mark_induction hv ?_ ?_
  · intro y hy w hw
    rw [act_cons,h x hx y hy,map_zero,zero_mul,zero_add]
    refine mark_induction (act_mark hI hx hw) ?_ ?_
    · intro a ha b hb
      rw [swap_neg]
      exact Submodule.neg_mem _ (Submodule.mul_mem_mul (single_mem ha) (mark_mem hy hb))
    · intro _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
  · intro _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb

def cross (u v : E L) : E L := d (u*v) - d u * v

lemma cross_cons (x : L) (u v : E L) :
    cross (ι ℚ x * u) v = u * act x v - ι ℚ x * cross u v := by
  unfold cross
  rw [mul_assoc,d_cons,d_cons,act_mul,sub_mul,mul_assoc,mul_sub]
  abel

lemma cross_scalar (r : ℚ) (v : E L) : cross (algebraMap ℚ _ r) v = r • d v := by
  rw [cross,d_scalar,zero_mul,sub_zero,← Algebra.smul_def,map_smul]

lemma cross_add (a b v : E L) : cross (a+b) v = cross a v + cross b v := by
  simp only [cross,add_mul,map_add]
  abel

lemma cross_zero (h : Distant I O) (hu : u ∈ W I p) (hv : v ∈ marked O 0) :
    cross u v = 0 := by
  induction hu using W_induction with
  | scalar r =>
    rw [marked_zero] at hv
    rw [cross_scalar,d_one_mem hv,smul_zero]
  | add _ _ _ _ _ ha hb => rw [cross_add,ha,hb,add_zero]
  | cons _ _ _ hx _ ih => rw [cross_cons,act_outer_only h hx hv,ih,mul_zero,mul_zero,sub_zero]

lemma cross_sep (h : Distant I O) (hI : Stable I) (hO : Stable O)
    (hu : u ∈ W I p) (hv : v ∈ marked O (q+1)) : cross u v ∈ sep I O p q := by
  induction hu using W_induction with
  | scalar r =>
    rw [cross_scalar,sep,W_zero,one_mul]
    exact Submodule.smul_mem _ r (d_mark hO hv)
  | add _ _ _ _ _ ha hb => rw [cross_add]; exact Submodule.add_mem _ ha hb
  | cons _ _ _ hx hw ih =>
    rw [cross_cons]
    exact Submodule.sub_mem _ (sep_left hw (act_outer_sep h hI hx hv)) (sep_cons hx ih)

lemma cross_filt (h : Distant I O) (hI : Stable I) (hO : Stable O)
    (hp : 1 ≤ p) (hu : u ∈ W I p) (hv : v ∈ marked O q) :
    cross u v ∈ filt I O (p+q) q := by
  cases q with
  | zero => rw [cross_zero h hu hv]; exact Submodule.zero_mem _
  | succ q => exact filt_sep hp (by omega) (by omega) (cross_sep h hI hO hu hv)

lemma d_filt (h : Distant I O) (hI : Stable I) (hO : Stable O)
    (hz : z ∈ filt I O (k+1) j) : d z ∈ filt I O k j := by
  refine filt_map d hz ?_
  intro p q hp hk hj a ha b hb
  have c : cross a b ∈ filt I O k j := by
    rw [show k=p+q by omega]
    exact filt_mono (by omega) (cross_filt h hI hO hp ha hb)
  have m : d a * b ∈ filt I O k j := by
    cases p with
    | zero => omega
    | succ p =>
      by_cases e : p = 0
      · subst p; rw [d_one_mem ha,zero_mul]; exact Submodule.zero_mem _
      · exact filt_mul (by omega : 1 ≤ p) (by omega) hj (d_mem hI ha) hb
  exact (sub_add_cancel _ _ : d (a*b) - d a * b + d a * b = d (a*b)) ▸
    Submodule.add_mem _ c m

lemma filt_degree (hz : z ∈ filt I O k j) : z ∈ W ⊤ k := by
  refine filt_map (T := W ⊤ k) (LinearMap.id : E L →ₗ[ℚ] E L) hz ?_
  intro p q _ hk _ a ha b hb
  rw [LinearMap.id_apply,← hk,Nat.add_assoc]
  apply join_mem (W_mono le_top ha)
  refine mark_induction hb ?_ ?_
  · intro _ _ _ hw; exact cons_mem Submodule.mem_top hw
  · intro _ _ ha hb; exact Submodule.add_mem _ ha hb

end
end HaefligerThurston.WeightedCE
