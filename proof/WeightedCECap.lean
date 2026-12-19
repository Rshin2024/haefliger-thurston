import WeightedCETruncate
import WeightedCEScale
import Mathlib.Data.List.OfFn

/-!
# Weighted homogeneous contractions kill the projected CE homology

This is the chain-level statement, with a witness in the target band.
The integer bound on the upper cutoff is sharpened to N > k(U−1).
-/

namespace HaefligerThurston.WeightedCE.Grading
noncomputable section
open ExteriorAlgebra

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
variable {G : Grading L} {D : Grading M} {a b C N U t : ℤ} {k : ℕ}
  {xs : List (Slot G)} {ys : List (Slot D)} {z : E L}

def weights (xs : List (Slot G)) (i : Fin xs.length) := (xs.get i).wt

lemma weights_sum (xs : List (Slot G)) : ∑ i, weights xs i = mass xs := by
  rw [← Fin.sum_ofFn]
  unfold weights mass
  rw [List.ofFn_comp',List.ofFn_get]

lemma good_weights : good a xs ↔ ∀ i, a ≤ weights xs i := List.forall_mem_iff_get

lemma plan_mass (T : Transfer (weights xs) (weights ys) a C) : mass ys = mass xs := by
  rw [← weights_sum,← weights_sum,T.total]

lemma plan_good (T : Transfer (weights xs) (weights ys) b C) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hab : (C+1)*b ≤ a) (hx : good a xs) : good b ys :=
  good_weights.mpr (T.positive hb hab (good_weights.mp hx) hC)

/-- Finite rational sums of output words of the required shape. -/
def outputs (xs : List (Slot G)) (D : Grading M) (b C : ℤ) :=
  Submodule.span ℚ {v : E M | ∃ ys : List (Slot D),
    ys.length = xs.length+1 ∧ Nonempty (Transfer (weights xs) (weights ys) b C) ∧ v = word ys}

lemma outputs_part (hb : 0 ≤ b) (hC : 0 ≤ C) (hab : (C+1)*b ≤ a) (hx : good a xs) :
    outputs xs D b C ≤ D.part b (xs.length+1) (mass xs) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨ys,hl,⟨T⟩,rfl⟩
  rw [SetLike.mem_coe,← hl,← plan_mass T]
  exact word_part (plan_good T hb hC hab hx)

def Pattern (G : Grading L) (D : Grading M) (b C : ℤ) (k : ℕ) (H : E L →ₗ[ℚ] E M) : Prop :=
  ∀ xs : List (Slot G), xs.length = k → H (word xs) ∈ outputs xs D b C

lemma pattern_pos {H : E L →ₗ[ℚ] E M} (shape : Pattern G D b C k H)
    (hb : 0 ≤ b) (hC : 0 ≤ C) (hab : (C+1)*b ≤ a) (hz : z ∈ G.pos a k) :
    H z ∈ D.pos b (k+1) := by
  refine pos_map H hz ?_
  intro t y hy
  refine part_map H hy ?_
  rintro xs hx rfl _
  exact part_pos (outputs_part hb hC hab hx (shape xs rfl))

structure GradedMap (G : Grading L) (D : Grading M) where
  f : L →ₗ[ℚ] M
  degrees : ∀ t, ∀ x ∈ G.G t, f x ∈ D.G t
  lie : LieOn f ⊤

namespace GradedMap
variable (F : GradedMap G D)

def send (x : Slot G) : Slot D := ⟨x.wt,F.f x.val,F.degrees _ _ x.pure⟩

def chain : E L →ₗ[ℚ] E M := (ExteriorAlgebra.map F.f).toLinearMap

lemma send_word (xs : List (Slot G)) :
    F.chain (word xs) = word (xs.map F.send) := by
  change ExteriorAlgebra.map F.f (word xs) = _
  induction xs with
  | nil => simp [word]
  | cons x xs ih => rw [word,List.map_cons,word,map_mul,map_apply_ι,ih]; rfl

lemma send_part (hz : z ∈ G.part a k t) : F.chain z ∈ D.part a k t := by
  refine part_map F.chain hz ?_
  rintro xs hx rfl rfl
  rw [F.send_word]
  have e : mass (xs.map F.send) = mass xs := by simp [mass,send,Function.comp_def]
  have g : good a (xs.map F.send) := by
    intro y hy
    obtain ⟨x,hx',rfl⟩ := List.mem_map.mp hy
    exact hx _ hx'
  simpa only [List.length_map,e] using word_part g

lemma send_pos (hz : z ∈ G.pos a k) : F.chain z ∈ D.pos a k :=
  pos_map F.chain hz (fun _ _ hy => part_pos (F.send_part hy))

lemma commutes_low (N : ℤ) (hz : z ∈ G.pos a k) :
    F.chain (G.low N z) = D.low N (F.chain z) := by
  refine pos_eq (F.chain ∘ₗ G.low N) (D.low N ∘ₗ F.chain) hz ?_
  intro t y hy
  rw [LinearMap.comp_apply,LinearMap.comp_apply,low_part N hy,low_part N (F.send_part hy)]
  split
  · rfl
  · exact map_zero _

lemma commutes_cut (N : ℤ) (hz : z ∈ G.pos a k) :
    F.chain (G.cut N z) = D.cut N (F.chain z) := by
  refine pos_eq (F.chain ∘ₗ G.cut N) (D.cut N ∘ₗ F.chain) hz ?_
  intro t y hy
  refine part_eq _ _ hy ?_
  intro xs _ _ _
  rw [LinearMap.comp_apply,LinearMap.comp_apply,F.send_word]
  by_cases e : ∀ x ∈ xs, x.wt < N
  · rw [cut_keeps e,F.send_word]
    symm
    apply cut_keeps
    intro x hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
    exact e w hw
  · push Not at e
    obtain ⟨w,hw,h⟩ := e
    have y : F.send w ∈ xs.map F.send := List.mem_map_of_mem hw
    rw [cut_kills (N := N) ⟨w,hw,h⟩,map_zero,cut_kills ⟨_,y,h⟩]

lemma induces (ha : 0 ≤ a) (hab : b ≤ a) (hUN : U ≤ N) (hz : z ∈ G.band a N k) :
    D.cut U (F.chain z) ∈ D.band b U k ∧
    D.bd U (D.cut U (F.chain z)) = D.cut U (F.chain (G.bd N z)) := by
  have z' := band_pos hz
  have fz := F.send_pos z'
  have e : d (F.chain z) = F.chain (d z) := F.lie.chain (pos_degree z')
  refine ⟨Submodule.mem_map.mpr ⟨_,pos_mono hab fz,rfl⟩,?_⟩
  change D.cut U (d (D.cut U (F.chain z))) = D.cut U (F.chain (G.cut N (d z)))
  rw [cut_d U ha fz,e,F.commutes_cut N (d_pos ha z'),cut_comp hUN (F.send_pos (d_pos ha z'))]

/-- A target primitive for each source cycle. The original homotopy is
only evaluated on low total weights. -/
theorem cap_sharp {H : E L →ₗ[ℚ] E M} (hC : 0 ≤ C) (hb : 0 ≤ b) (hab : (C+1)*b ≤ a)
    (hN : (k : ℤ)*(U-1) < N)
    (contract : ∀ x ∈ W (⊤ : Submodule ℚ L) k, d (H x) + H (d x) = F.chain x)
    (shape : Pattern G D b C k H) (hz : z ∈ G.band a N k) (hc : G.bd N z = 0) :
    ∃ y ∈ D.band b U (k+1), D.bd U y = D.cut U (F.chain z) := by
  have ha := (mul_nonneg (by omega : 0 ≤ C+1) hb).trans hab
  have z' := band_pos hz
  have m := low_pos N z'
  have w := pattern_pos shape hb hC hab m
  have e := contract _ (pos_degree m)
  rw [lift_low ha z' hc,map_zero,add_zero] at e
  refine ⟨_,Submodule.mem_map.mpr ⟨_,w,rfl⟩,?_⟩
  change D.cut U (d (D.cut U (H (G.low N z)))) = _
  rw [cut_d U hb w,e,F.commutes_low N z',cut_low hN (F.send_pos z')]

theorem cap {H : E L →ₗ[ℚ] E M} (hk : 1 ≤ k) (hC : 0 ≤ C) (hb : 1 ≤ b) (hab : (C+1)*b ≤ a)
    (hN : (k : ℤ)*U ≤ N)
    (contract : ∀ x ∈ W (⊤ : Submodule ℚ L) k, d (H x) + H (d x) = F.chain x)
    (shape : Pattern G D b C k H) (hz : z ∈ G.band a N k) (hc : G.bd N z = 0) :
    ∃ y ∈ D.band b U (k+1), D.bd U y = D.cut U (F.chain z) :=
  F.cap_sharp hC (by omega) hab (by rw [mul_sub,mul_one]; omega) contract shape hz hc

end GradedMap
end
end HaefligerThurston.WeightedCE.Grading
