import WeightedCEWeights

/-!
# The CE differential on a truncated positive algebra

The complex is represented by the image of the slot mask and differential
cut N ∘ d. This file proves that it is a complex, that smaller masks
give chain maps, and that a truncated cycle lifts in total weights below N.
-/

namespace HaefligerThurston.WeightedCE.Grading
noncomputable section
open ExteriorAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {G : Grading L}
variable {a t N U : ℤ} {k : ℕ} {z : E L} {x y : Slot G} {xs : List (Slot G)}

lemma cut_comp (hUN : U ≤ N) (hz : z ∈ G.pos a k) : G.cut U (G.cut N z) = G.cut U z := by
  refine pos_eq (G.cut U ∘ₗ G.cut N) (G.cut U) hz ?_
  intro t w hw
  refine part_eq _ _ hw ?_
  intro xs _ _ _
  rw [LinearMap.comp_apply]
  by_cases e : ∀ x ∈ xs, x.wt < N
  · rw [cut_keeps e]
  · push Not at e
    obtain ⟨x,hx,h⟩ := e
    rw [cut_kills (N := N) ⟨x,hx,h⟩,map_zero,cut_kills ⟨x,hx,hUN.trans h⟩]

lemma mask_bracket (N : ℤ) (hx : 0 ≤ x.wt) (hy : 0 ≤ y.wt) :
    G.mask N ⁅G.mask N x.val,G.mask N y.val⁆ = G.mask N ⁅x.val,y.val⁆ := by
  have e : G.mask N ⁅x.val,y.val⁆ = if x.wt+y.wt < N then ⁅x.val,y.val⁆ else 0 :=
    mask_pure N (br x y)
  rw [mask_pure,mask_pure]
  split
  · split
    · rfl
    · rw [lie_zero,map_zero,e,ite_eq_right (by omega)]
  · rw [zero_lie,map_zero,e,ite_eq_right (by omega)]

lemma cut_act (N : ℤ) (ha : 0 ≤ a) (hx : a ≤ x.wt) (hs : good a xs) :
    G.cut N (act (G.mask N x.val) (G.cut N (word xs))) = G.cut N (act x.val (word xs)) := by
  induction xs with
  | nil => simp [word,cut]
  | cons y xs ih =>
    obtain ⟨hy,hys⟩ := good_cons.mp hs
    have ey : G.cut N (G.cut N (ι ℚ y.val)) = G.cut N (ι ℚ y.val) := by
      rw [cut_single,mask_pure]; split
      · rw [cut_single,mask_pure,ite_eq_left (by assumption)]
      · rw [map_zero,map_zero]
    rw [word,cut_mul,act_cons,cut_single,act_cons,map_add,map_add,cut_mul,cut_mul,cut_mul,cut_mul,
      cut_single,mask_bracket N (ha.trans hx) (ha.trans hy),cut_single,ih hys,
      cut_comp le_rfl (word_pos hys)]
    rw [cut_single,cut_single] at ey
    rw [ey,cut_single,cut_single]

lemma cut_d_word (N : ℤ) (ha : 0 ≤ a) (hs : good a xs) :
    G.cut N (d (G.cut N (word xs))) = G.cut N (d (word xs)) := by
  induction xs with
  | nil => simp [word,cut]
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := good_cons.mp hs
    have e : G.cut N (ι ℚ (G.mask N x.val)) = G.cut N (ι ℚ x.val) := by
      rw [mask_pure]; split
      · rfl
      · rw [map_zero,map_zero,cut_single,mask_pure,ite_eq_right (by assumption),map_zero]
    rw [word,cut_mul,cut_single,d_cons,d_cons,map_sub,map_sub,cut_act N ha hx hxs,
        cut_mul,cut_mul,e,ih hxs]

lemma cut_d (N : ℤ) (ha : 0 ≤ a) (hz : z ∈ G.pos a k) :
    G.cut N (d (G.cut N z)) = G.cut N (d z) := by
  refine pos_eq (G.cut N ∘ₗ d ∘ₗ G.cut N) (G.cut N ∘ₗ d) hz ?_
  intro t y hy
  exact part_eq _ _ hy (fun _ hs _ _ => cut_d_word N ha hs)

def band (G : Grading L) (a N : ℤ) (k : ℕ) := (G.pos a k).map (G.cut N)
def bd (G : Grading L) (N : ℤ) := G.cut N ∘ₗ d

lemma band_pos (hz : z ∈ G.band a N k) : z ∈ G.pos a k := by
  obtain ⟨y,hy,rfl⟩ := hz
  exact cut_pos N hy

lemma band_fixed (hz : z ∈ G.band a N k) : G.cut N z = z := by
  obtain ⟨y,hy,rfl⟩ := hz
  exact cut_comp le_rfl hy

lemma bd_mem (ha : 0 ≤ a) (hz : z ∈ G.band a N k) : G.bd N z ∈ G.band a N (k-1) :=
  Submodule.mem_map.mpr ⟨_,d_pos ha (band_pos hz),rfl⟩

lemma bd_sq (ha : 0 ≤ a) (hz : z ∈ G.band a N k) : G.bd N (G.bd N z) = 0 := by
  change G.cut N (d (G.cut N (d z))) = 0
  rw [cut_d N ha (d_pos ha (band_pos hz)),d_sq,map_zero]

lemma band_image {b : ℤ} (h : b ≤ a) (U : ℤ) (hz : z ∈ G.band a N k) :
    G.cut U z ∈ G.band b U k :=
  Submodule.mem_map.mpr ⟨z,pos_mono h (band_pos hz),rfl⟩

lemma band_chain (ha : 0 ≤ a) (hUN : U ≤ N) (hz : z ∈ G.band a N k) :
    G.bd U (G.cut U z) = G.cut U (G.bd N z) := by
  change G.cut U (d (G.cut U z)) = G.cut U (G.cut N (d z))
  rw [cut_d U ha (band_pos hz),cut_comp hUN (d_pos ha (band_pos hz))]

lemma wt_le_mass (ha : 0 ≤ a) (h : good a xs) (hx : x ∈ xs) : x.wt ≤ mass xs := by
  induction xs with
  | nil => simp at hx
  | cons y xs ih =>
    obtain ⟨hy,hys⟩ := good_cons.mp h
    rw [mass_cons]
    rcases List.mem_cons.mp hx with rfl|hx
    · exact le_add_of_nonneg_right (good_mass ha hys)
    · exact (ih hys hx).trans (le_add_of_nonneg_left (ha.trans hy))

lemma cut_small (ha : 0 ≤ a) (ht : t < N) (hz : z ∈ G.part a k t) :
    G.cut N z = z := by
  refine part_eq (G.cut N) LinearMap.id hz ?_
  rintro xs h _ rfl
  exact cut_keeps (fun _ hx => lt_of_le_of_lt (wt_le_mass ha h hx) ht)

lemma mass_bound (h : ∀ x ∈ xs, x.wt < U) : mass xs ≤ (xs.length : ℤ)*(U-1) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have a := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [mass_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    omega

lemma cut_large (ht : (k : ℤ)*(U-1) < t) (hz : z ∈ G.part a k t) :
    G.cut U z = 0 := by
  refine part_eq (G.cut U) 0 hz ?_
  rintro xs h rfl rfl
  apply cut_kills
  by_contra! he
  have a := mass_bound he
  exact (not_le_of_gt ht) a

/-- On low total weights, the projected differential agrees with the full
differential, including on inhomogeneous cycles. -/
theorem lift_low (ha : 0 ≤ a) (hz : z ∈ G.pos a k) (hc : G.bd N z = 0) :
    d (G.low N z) = 0 := by
  have eq : d (G.low N z) = G.low N (G.bd N z) := by
    refine pos_eq (d ∘ₗ G.low N) (G.low N ∘ₗ G.bd N) hz ?_
    intro t y hy
    change d (G.low N y) = G.low N (G.cut N (d y))
    rw [low_part N hy,low_part N (cut_part N (d_part ha hy))]
    split
    · exact (cut_small ha (by assumption) (d_part ha hy)).symm
    · exact map_zero _
  rw [eq,hc,map_zero]

theorem cut_low (hN : (k : ℤ)*(U-1) < N) (hz : z ∈ G.pos a k) :
    G.cut U (G.low N z) = G.cut U z := by
  refine pos_eq (G.cut U ∘ₗ G.low N) (G.cut U) hz ?_
  intro t y hy
  rw [LinearMap.comp_apply,low_part N hy]
  split
  · rfl
  · rw [map_zero,cut_large (lt_of_lt_of_le hN (by omega)) hy]

end
end HaefligerThurston.WeightedCE.Grading
