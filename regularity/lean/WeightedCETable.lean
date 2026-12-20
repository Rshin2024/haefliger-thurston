import WeightedCESeriesBound

/-!
# From a finite row-by-row estimate to the corrected weighted contraction

A uniform bound on the whole uncorrected formula is not an input here.
Each polynomial word has a finite list of successors and a finite shift
bound in a single horizontal step. The list and bound may vary freely
with the starting word.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open Grading Words

variable {M : Type} [LieRing M] [LieAlgebra ℚ M] {G : Grading M}
  {I O J : Submodule ℚ M} {n k : ℕ} {H : ℤ → E M →ₗ[ℚ] E M}
  {C b : ℤ} {z : E M}

lemma Words.RawBound.maps (bound : RawBound G C k H) (hb : 1 ≤ b)
    (hz : z ∈ W (G.lower (C*b)) (k+1)) : H b z ∈ W (G.lower b) (k+2) := by
  have h := bound b hb 0 le_rfl z
  rw [add_zero,same_mark] at h
  exact (h hz).1

lemma Words.RawBound.desc (bound : RawBound G C k H) (hb : 1 ≤ b)
    (hz : z ∈ W (G.lower (C*b)) (k+1)) (w : ℤ) :
    G.cut (b+w) (H b (G.cut (C*b+w) z)) = G.cut (b+w) (H b z) := by
  refine pos_eq (G.cut (b+w) ∘ₗ H b ∘ₗ G.cut (C*b+w)) (G.cut (b+w) ∘ₗ H b)
    (lower_pos hz) ?_
  intro t y hy
  refine part_eq _ _ hy ?_
  intro xs hx hl _
  simp only [LinearMap.comp_apply]
  by_cases e : ∀ x ∈ xs, x.wt < C*b+w
  · rw [cut_keeps e]
  · push Not at e
    obtain ⟨x,hm,high⟩ := e
    rw [cut_kills (N := C*b+w) ⟨x,hm,high⟩,map_zero,map_zero]
    have hx' := hx x hm
    have he : ∃ x ∈ xs, C*b+max w 0 ≤ x.wt := ⟨x,hm,by omega⟩
    have v := word_marked hx he
    rw [hl,Nat.add_sub_cancel] at v
    have out := bound b hb (max w 0) (by omega) _ v
    have kill := LinearMap.mem_ker.mp out.2
    have s := cut_comp (by omega : b+w ≤ b+max w 0) (lower_pos out.1)
    rw [kill,map_zero] at s
    exact s

theorem raw_window (bound : ∀ k < n, RawBound G C k H) (hb : 1 ≤ b) :
    Window G (C*b) b n (overwrite 0 (H b) 0) := by
  constructor
  · intro k hk x hx
    cases k with
    | zero =>
      rw [overwrite_on _ _ (W_mono le_top hx),LinearMap.zero_apply]
      exact Submodule.zero_mem _
    | succ k =>
      rw [overwrite_off _ _ (W_mono le_top hx) (by omega)]
      exact (bound k hk).maps hb hx
  · intro k hk x hx w
    cases k with
    | zero =>
      rw [W_zero] at hx
      obtain ⟨r,rfl⟩ := Submodule.mem_one.mp hx
      simp [cut]
    | succ k =>
      rw [overwrite_off _ _ (W_mono le_top (cut_lower (C*b+w) hx)) (by omega),
          overwrite_off _ _ (W_mono le_top hx) (by omega)]
      exact (bound k hk).desc hb hx w

structure TableModel (G : Grading M) (I O J : Submodule ℚ M) (n : ℕ)
    (L : ℤ → Type) [∀ b, LieRing (L b)] [∀ b, LieAlgebra ℚ (L b)] where
  P : ∀ b, Submodule ℚ (L b)
  B : ∀ b, Submodule ℚ (L b)
  S : ∀ b, Semidirect (P b) (B b)
  rows : Family S n
  chart : ∀ b, Preliminary I O J (B b)
  label : Type
  words : Words G S chart label
  finite : ∀ h : rows.Choices, FiniteStep words n (rows.horizontal h)

section Table
variable {X : ℤ → Type} [∀ b, LieRing (X b)] [∀ b, LieAlgebra ℚ (X b)]
  (R : TableModel G I O J n X)
include R

theorem TableModel.rough : Rough G I O J n := by
  let h := R.rows.chosen
  obtain ⟨C,hC,bound⟩ := uniform_raw h (R.finite h)
  refine ⟨C,hC,?_⟩
  intro b hb
  let U := R.rows.total h b
  let Q := R.chart b
  have e (p : ℕ) (hp : p < n) (w) (hw : w ∈ W (R.B b) (p+1)) :=
    R.rows.total_id h b hp hw
  refine ⟨overwrite 0 (Q.raw U) 0,overwrite_zero _,normalize_move ?_,raw_window bound hb,?_⟩
  · intro k hk hn z hz
    cases k with
    | zero => omega
    | succ p => exact Q.raw_mem U hz (fun w hw => (e p (by omega) _ hw).2)
  · intro k hk hn z hz
    cases k with
    | zero => omega
    | succ p =>
      rw [Q.raw_normalized U hz]
      exact Q.raw_residual U hz (e p (by omega))

end Table

inductive HasTable (G : Grading M) (I O J : Submodule ℚ M) (n : ℕ) : Prop
  | mk {X : ℤ → Type} [∀ b, LieRing (X b)] [∀ b, LieAlgebra ℚ (X b)]
      (Q : TableModel G I O J n X)

theorem table_contraction {R : Type} [LinearOrder R] [DenselyOrdered R] {F : R → Submodule ℚ M}
    (input : ∀ s t, s < t → ∃ stop, s < stop ∧ ∃ O, Corridor G F stop t O ∧
      HasTable G (F s) O (F t) n) :
    ∀ s t, s < t → UniformLocal G (F s) (F t) n := by
  refine weighted_support_induction ?_
  intro s t h
  obtain ⟨stop,hs,O,c,⟨Q⟩⟩ := input s t h
  exact ⟨_,hs,_,c,Q.rough⟩

end
end HaefligerThurston.WeightedCE
