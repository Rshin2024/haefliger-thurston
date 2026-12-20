import WeightedCEOptimal
import WeightedCETorus

/-!
# Lower exponent subspaces of the exterior algebra

The positive CE chains are the exterior powers of a linear subspace.
This gives access to the cutoff-splitting and partition operators.
-/

namespace HaefligerThurston.WeightedCE.Grading
noncomputable section
open ExteriorAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {G : Grading L}
  {a b c w : ℤ} {k n p : ℕ} {z : E L} {x : L}

def lower (G : Grading L) (a : ℤ) := Submodule.span ℚ {x | ∃ t ≥ a, x ∈ G.G t}

lemma pure_lower {t : ℤ} (ha : a ≤ t) (hx : x ∈ G.G t) : x ∈ G.lower a :=
  Submodule.subset_span ⟨_,ha,hx⟩

lemma word_lower {xs : List (Slot G)} (h : good a xs) : word xs ∈ W (G.lower a) xs.length := by
  induction xs with
  | nil => exact unit_mem
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := good_cons.mp h
    exact cons_mem (pure_lower hx x.pure) (ih hxs)

lemma left_pure {x : Slot G} (hx : a ≤ x.wt) (hz : z ∈ G.pos a k) :
    ι ℚ x.val * z ∈ G.pos a (k+1) :=
  pos_map (leftMul (ι ℚ x.val)) (T := G.pos a (k+1)) hz
    (fun _ _ hy => part_pos (cons_part hx hy))

def prefixMap (z : E L) : L →ₗ[ℚ] E L where
  toFun x := ι ℚ x * z
  map_add' := by intros; simp [add_mul]
  map_smul' := by intros; simp

lemma left_lower (hx : x ∈ G.lower a) (hz : z ∈ G.pos a k) :
    ι ℚ x * z ∈ G.pos a (k+1) := by
  refine show x ∈ (G.pos a (k+1)).comap (prefixMap z) from Submodule.span_le.mpr ?_ hx
  rintro y ⟨t,ht,hy⟩
  exact left_pure (x := ⟨t,y,hy⟩) ht hz

theorem pos_equals (G : Grading L) (a : ℤ) (k : ℕ) : G.pos a k = W (G.lower a) k := by
  apply le_antisymm
  · intro z hz
    refine pos_map (LinearMap.id : E L →ₗ[ℚ] E L) (T := W (G.lower a) k) hz ?_
    intro t y hy
    refine part_map LinearMap.id hy ?_
    rintro xs h rfl _
    exact word_lower h
  · intro z hz
    induction hz using W_induction with
    | scalar r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (word_pos (G := G) (xs := []) (a := a) (by simp [good]))
    | add _ _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
    | cons _ _ _ hx _ ih => exact left_lower hx ih

lemma lower_pos (hz : z ∈ W (G.lower a) k) : z ∈ G.pos a k := by rwa [pos_equals]

lemma pos_lower (hz : z ∈ G.pos a k) : z ∈ W (G.lower a) k := by rwa [← pos_equals]

lemma lower_mono (h : b ≤ a) : G.lower a ≤ G.lower b := by
  apply Submodule.span_le.mpr
  rintro x ⟨t,ht,hx⟩
  exact pure_lower (h.trans ht) hx

lemma cut_lower (N : ℤ) (hz : z ∈ W (G.lower a) k) : G.cut N z ∈ W (G.lower a) k :=
  pos_lower (cut_pos N (lower_pos hz))

lemma mask_lower (N : ℤ) (hx : x ∈ G.lower a) : G.mask N x ∈ G.lower a := by
  refine show x ∈ (G.lower a).comap (G.mask N) from Submodule.span_le.mpr ?_ hx
  rintro y ⟨t,ht,hy⟩
  change G.mask N y ∈ G.lower a
  have e : G.mask N y = if t < N then y else 0 := mask_pure N (⟨t,y,hy⟩ : Slot G)
  rw [e]
  split
  · exact pure_lower ht hy
  · exact Submodule.zero_mem _

lemma cut_σ (N : ℤ) (z : E L) : G.cut N (σ z) = σ (G.cut N z) := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap r => simp [cut]
  | add _ _ ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | ι_mul z y ih =>
    rw [map_mul σ,σ_ι,cut_mul,map_neg,cut_single,ih,cut_mul,cut_single,map_mul σ,σ_ι]

def Graded (G : Grading L) (θ : L →ₗ[ℚ] L) := ∀ t, ∀ x ∈ G.G t, θ x ∈ G.G t

variable {θ : L →ₗ[ℚ] L}

lemma Graded.lower (ht : G.Graded θ) (hx : x ∈ G.lower a) : θ x ∈ G.lower a := by
  refine show x ∈ (G.lower a).comap θ from Submodule.span_le.mpr ?_ hx
  rintro y ⟨t,he,hy⟩
  exact pure_lower he (ht t _ hy)

lemma Graded.comm (ht : G.Graded θ) (N : ℤ) (hx : x ∈ G.lower a) :
    G.mask N (θ x) = θ (G.mask N x) := by
  have le : G.lower a ≤ LinearMap.ker (G.mask N ∘ₗ θ - θ ∘ₗ G.mask N) := by
    apply Submodule.span_le.mpr
    rintro y ⟨t,_,hy⟩
    have e : G.mask N y = if t < N then y else 0 := mask_pure N (⟨t,y,hy⟩ : Slot G)
    have f : G.mask N (θ y) = if t < N then θ y else 0 :=
      mask_pure N (⟨t,θ y,ht t y hy⟩ : Slot G)
    rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.comp_apply,
      LinearMap.comp_apply,e,f]
    split <;> simp
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (le hx))

lemma Graded.complement (ht : G.Graded θ) : G.Graded (LinearMap.id - θ) :=
  fun t x hx => Submodule.sub_mem _ hx (ht t x hx)

end
end HaefligerThurston.WeightedCE.Grading
