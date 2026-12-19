import WeightedCEWindowChart

/-!
# A marked high exponent in a positive complex

The first slot has the higher lower bound. Other positions can be
moved to the front by antisymmetry. Taking the differential preserves
the higher mark because every bracket containing it still has at
least that exponent.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open ExteriorAlgebra Grading

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {I J : Submodule ℚ L} {p q : ℕ} {u v : E L} {x : L}

def markedIn (J I : Submodule ℚ L) (q : ℕ) := J.map (ι ℚ) * W I q

lemma markIn (hx : x ∈ J) (hu : u ∈ W I q) : ι ℚ x * u ∈ markedIn J I q :=
  Submodule.mul_mem_mul (Submodule.mem_map.mpr ⟨x,hx,rfl⟩) hu

lemma markWithin (h : J ≤ I) (hu : u ∈ markedIn J I q) : u ∈ W I (q+1) := by
  refine Submodule.mul_induction_on hu ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩ v hv; exact cons_mem (h hx) hv
  · intro _ _ ha hb; exact Submodule.add_mem _ ha hb

lemma same_mark (I : Submodule ℚ L) (q : ℕ) : markedIn I I q = W I (q+1) :=
  W_succ.symm

lemma prefix_markIn (hx : x ∈ I) (hu : u ∈ markedIn J I q) :
    ι ℚ x * u ∈ markedIn J I (q+1) := by
  refine Submodule.mul_induction_on hu ?_ ?_
  · rintro _ ⟨y,hy,rfl⟩ z hz
    rw [swap_neg]
    exact Submodule.neg_mem _ (markIn hy (cons_mem hx hz))
  · intro _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb

def Closes (J I : Submodule ℚ L) := ∀ x ∈ J, ∀ y ∈ I, ⁅x,y⁆ ∈ J

lemma act_within (h : Closes I I) (hx : x ∈ I) (hu : u ∈ W I q) :
    act x u ∈ W I q := by
  induction hu using W_induction with
  | scalar r => rw [act_scalar]; exact Submodule.zero_mem _
  | add _ _ _ _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | cons _ _ _ hy hz ih =>
    rw [act_cons]; exact Submodule.add_mem _ (cons_mem (h _ hx _ hy) hz) (cons_mem hy ih)

lemma d_within (h : Closes I I) (hu : u ∈ W I (q+1)) : d u ∈ W I q := by
  induction q generalizing u with
  | zero => rw [d_one_mem hu]; exact Submodule.zero_mem _
  | succ q ih =>
    refine W_succ_induction hu ?_ ?_
    · intro x hx z hz
      rw [d_cons]; exact Submodule.sub_mem _ (act_within h hx hz) (cons_mem hx (ih hz))
    · intro _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb

lemma act_markIn (h : Closes J I) (hx : x ∈ J) (hu : u ∈ W I (q+1)) :
    act x u ∈ markedIn J I q := by
  induction q generalizing u with
  | zero =>
    rw [W_one] at hu
    obtain ⟨y,hy,rfl⟩ := hu
    rw [act_single,markedIn,W_zero,mul_one]
    exact Submodule.mem_map.mpr ⟨_,h _ hx _ hy,rfl⟩
  | succ q ih =>
    refine W_succ_induction hu ?_ ?_
    · intro y hy z hz
      rw [act_cons]
      exact Submodule.add_mem _ (markIn (h _ hx _ hy) hz) (prefix_markIn hy (ih hz))
    · intro _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb

lemma d_markIn (h : Closes J I) (e : Closes I I) (hu : u ∈ markedIn J I (q+1)) :
    d u ∈ markedIn J I q := by
  refine Submodule.mul_induction_on hu ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩ z hz
    rw [d_cons]
    exact Submodule.sub_mem _ (act_markIn h hx hz) (markIn hx (d_within e hz))
  · intro _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb

namespace Grading
variable {G : Grading L} {a b : ℤ}

lemma lower_closes (h : 0 ≤ b) : Closes (G.lower a) (G.lower b) := by
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨r,hr,mx⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨t,ht,my⟩ := hy
      exact pure_lower (by omega : a ≤ r+t) (G.bracket r t x mx y my)
    | zero => rw [lie_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ h1 h2 => rw [lie_add]; exact Submodule.add_mem _ h1 h2
    | smul r _ _ ih => rw [lie_smul]; exact Submodule.smul_mem _ _ ih
  | zero => rw [zero_lie]; exact Submodule.zero_mem _
  | add _ _ _ _ h1 h2 => rw [add_lie]; exact Submodule.add_mem _ h1 h2
  | smul r _ _ ih => rw [smul_lie]; exact Submodule.smul_mem _ _ ih

lemma lower_killed (hx : x ∈ G.lower a) (h : b ≤ a) : G.mask b x = 0 := by
  refine show x ∈ LinearMap.ker (G.mask b) from Submodule.span_le.mpr ?_ hx
  rintro y ⟨t,ht,hy⟩
  have e : G.mask b y = if t < b then y else 0 := mask_pure b (⟨t,y,hy⟩ : Slot G)
  rw [ite_eq_right (by omega)] at e
  exact e

lemma marked_killed (hu : u ∈ markedIn (G.lower a) I q) (h : b ≤ a) : G.cut b u = 0 := by
  refine Submodule.mul_induction_on hu ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩ z hz
    rw [cut_mul,cut_single,lower_killed hx h,map_zero,zero_mul]
  · intro _ _ ha hb; rw [map_add,ha,hb,add_zero]

lemma word_marked {xs : List (Slot G)} (h : good a xs) (he : ∃ x ∈ xs, b ≤ x.wt) :
    word xs ∈ markedIn (G.lower b) (G.lower a) (xs.length-1) := by
  induction xs with
  | nil => simp at he
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := good_cons.mp h
    rw [List.length_cons,Nat.add_sub_cancel,word]
    obtain ⟨y,hy,hw⟩ := he
    rcases List.mem_cons.mp hy with rfl|hy
    · exact markIn (pure_lower hw y.pure) (word_lower hxs)
    · cases xs with
      | nil => simp at hy
      | cons z zs => exact prefix_markIn (pure_lower hx x.pure) (ih hxs ⟨_,hy,hw⟩)

end Grading

lemma map_markIn {I' J' : Submodule ℚ M} {f : L →ₗ[ℚ] M} (h : ∀ x ∈ J, f x ∈ J')
    (e : ∀ x ∈ I, f x ∈ I') (hu : u ∈ markedIn J I q) :
    ExteriorAlgebra.map f u ∈ markedIn J' I' q := by
  refine Submodule.mul_induction_on hu ?_ ?_
  · rintro _ ⟨x,hx,rfl⟩ z hz
    rw [map_mul,map_apply_ι]; exact markIn (h _ hx) (map_mem f e hz)
  · intro _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb

end
end HaefligerThurston.WeightedCE
