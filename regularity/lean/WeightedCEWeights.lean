import WeightedCEGrade

/-!
# The projections by total weight and by individual slot

The two cutoffs are different. The first is a linear map obtained by a
fold with a translated index in ℤ. The second is an algebra homomorphism
induced by projecting each homogeneous field separately.
-/

namespace HaefligerThurston.WeightedCE.Grading
noncomputable section
open ExteriorAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℚ L]
variable (G : Grading L)

def shift (i : ℤ) : L →ₗ[ℚ] (ℤ → E L) →ₗ[ℚ] (ℤ → E L) :=
  LinearMap.mk₂ ℚ (fun x F t => ι ℚ x * F (t+i))
    (by intro x y F; funext t; simp [add_mul])
    (by intro r x F; funext t; simp)
    (by intro x F H; funext t; simp [mul_add])
    (by intro r x F; funext t; simp)

def increment : L →ₗ[ℚ] (ℤ → E L) →ₗ[ℚ] (ℤ → E L) :=
  Finsupp.lsum ℚ shift ∘ₗ G.coeff

lemma increment_apply (x : L) (F : ℤ → E L) (t : ℤ) :
    G.increment x F t = ∑ i ∈ (G.coeff x).support, ι ℚ (G.coeff x i) * F (t+i) := by
  rw [increment,LinearMap.comp_apply,Finsupp.lsum_apply,Finsupp.sum,LinearMap.sum_apply,
    Finset.sum_apply]
  rfl

lemma increment_pure (x : Slot G) (F : ℤ → E L) (t : ℤ) :
    G.increment x.val F t = ι ℚ x.val * F (t+x.wt) := by
  rw [increment,LinearMap.comp_apply,G.single _ _ x.pure,Finsupp.lsum_single]
  rfl

lemma increment_sq (x : L) (F : ℤ → E L) : G.increment x (G.increment x F) = 0 := by
  funext t
  rw [Pi.zero_apply]
  suffices h : G.increment x (G.increment x F) t + G.increment x (G.increment x F) t = 0 by
    rw [← two_smul ℚ] at h
    exact (smul_eq_zero.mp h).resolve_left (by norm_num)
  simp only [G.increment_apply,Finset.mul_sum]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  rw [show t+j+i=t+i+j by omega,swap]

def massFold (N : ℤ) : E L →ₗ[ℚ] (ℤ → E L) :=
  CliffordAlgebra.foldr 0 G.increment (by intro x F; rw [G.increment_sq]; simp)
    (fun t => if t < N then 1 else 0)

def low (N : ℤ) : E L →ₗ[ℚ] E L where
  toFun z := G.massFold N z 0
  map_add' := by intros; simp
  map_smul' := by intros; simp

def mask (N : ℤ) : L →ₗ[ℚ] L :=
  Finsupp.lsum ℚ (fun i : ℤ => if i < N then (LinearMap.id : L →ₗ[ℚ] L) else 0) ∘ₗ G.coeff

def cut (N : ℤ) : E L →ₗ[ℚ] E L := (ExteriorAlgebra.map (G.mask N)).toLinearMap

variable {G} {a t N U : ℤ} {k : ℕ} {z : E L} {xs : List (Slot G)}

lemma mask_pure (N : ℤ) (x : Slot G) : G.mask N x.val = if x.wt < N then x.val else 0 := by
  rw [mask,LinearMap.comp_apply,G.single _ _ x.pure,Finsupp.lsum_single]
  split <;> rfl

lemma cut_mul (N : ℤ) (u v : E L) : G.cut N (u*v) = G.cut N u * G.cut N v :=
  map_mul (ExteriorAlgebra.map (G.mask N)) _ _

lemma cut_single (N : ℤ) (x : L) : G.cut N (ι ℚ x) = ι ℚ (G.mask N x) := map_apply_ι _ _

lemma massFold_word (N t : ℤ) (xs : List (Slot G)) :
    G.massFold N (word xs) t = if t + mass xs < N then word xs else 0 := by
  induction xs generalizing t with
  | nil => rw [word,mass_nil,add_zero,massFold,CliffordAlgebra.foldr_one]
  | cons x xs ih =>
    rw [word,mass_cons,← add_assoc]
    have e : G.massFold N (ι ℚ x.val * word xs) = G.increment x.val (G.massFold N (word xs)) := by
      unfold massFold; rw [CliffordAlgebra.foldr_mul,CliffordAlgebra.foldr_ι]
    rw [e,increment_pure,ih]
    split <;> simp

lemma low_part (N : ℤ) (hz : z ∈ G.part a k t) :
    G.low N z = if t < N then z else 0 := by
  by_cases e : t < N
  · rw [ite_eq_left e]
    refine part_eq (G.low N) LinearMap.id hz ?_
    intro xs _ _ ht
    change G.massFold N (word xs) 0 = word xs
    simp [massFold_word,ht,e]
  · rw [ite_eq_right e]
    refine part_eq (G.low N) 0 hz ?_
    intro xs _ _ ht
    change G.massFold N (word xs) 0 = 0
    simp [massFold_word,ht,e]

lemma low_pos (N : ℤ) (hz : z ∈ G.pos a k) : G.low N z ∈ G.pos a k := by
  refine pos_map (G.low N) hz ?_
  intro t y hy
  rw [low_part N hy]
  split
  · exact part_pos hy
  · exact Submodule.zero_mem _

lemma cut_keeps (h : ∀ x ∈ xs, x.wt < N) : G.cut N (word xs) = word xs := by
  induction xs with
  | nil => exact map_one (ExteriorAlgebra.map _)
  | cons x xs ih =>
    rw [word,cut_mul,cut_single,mask_pure,ite_eq_left (h x List.mem_cons_self),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

lemma cut_kills (h : ∃ x ∈ xs, N ≤ x.wt) : G.cut N (word xs) = 0 := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    rw [word,cut_mul]
    obtain ⟨y,hy,hw⟩ := h
    rcases List.mem_cons.mp hy with rfl | hy
    · rw [cut_single,mask_pure,ite_eq_right (not_lt.mpr hw),map_zero,zero_mul]
    · rw [ih ⟨_,hy,hw⟩,mul_zero]

lemma cut_part (N : ℤ) (hz : z ∈ G.part a k t) : G.cut N z ∈ G.part a k t := by
  refine part_map (G.cut N) hz ?_
  rintro xs h rfl rfl
  by_cases e : ∀ x ∈ xs, x.wt < N
  · rw [cut_keeps e]; exact word_part h
  · push Not at e
    rw [cut_kills e]; exact Submodule.zero_mem _

lemma cut_pos (N : ℤ) (hz : z ∈ G.pos a k) : G.cut N z ∈ G.pos a k :=
  pos_map _ hz (fun _ _ hy => part_pos (cut_part N hy))

end
end HaefligerThurston.WeightedCE.Grading
