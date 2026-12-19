import WeightedCEMarked

/-!
# Finite polynomial words and marked supported slots

A label denotes the entire polynomial wedge. The remaining q+1 slots
are supported fields, all of weight at least r, one of weight at least
r+w. Keeping one such distinguished slot suffices to propagate every
fixed-width cutoff simultaneously.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open Grading ExteriorAlgebra

variable {M : Type} [LieRing M] [LieAlgebra ℚ M] {I O J : Submodule ℚ M}
  {L : ℤ → Type} [∀ b, LieRing (L b)] [∀ b, LieAlgebra ℚ (L b)]
  {P B : ∀ b, Submodule ℚ (L b)} {G : Grading M}
  {S : ∀ b, Semidirect (P b) (B b)} {Q : ∀ b, Preliminary I O J (B b)}
  {α : Type}

/-- The empty polynomial word and all polynomial labels used by a
family of free lifts. The last condition expresses the positivity
of polynomial exponents after applying the cutoff. -/
structure Words (G : Grading M) (S : ∀ b, Semidirect (P b) (B b))
    (Q : ∀ b, Preliminary I O J (B b)) (α : Type) where
  deg : α → ℕ
  poly : ∀ b, α → E (L b)
  empty : α
  deg_empty : deg empty = 0
  poly_empty : ∀ b, poly b empty = 1
  in_P : ∀ b j, poly b j ∈ W (P b) (deg j)
  positive : ∀ b, 1 ≤ b → ∀ j, ExteriorAlgebra.map (Q b).cutoff (poly b j) ∈ W (G.lower b) (deg j)
  ordinary : ∀ b, 1 ≤ b → ∀ a : ℤ, ∀ x ∈ G.lower a, (Q b).ordinary x ∈ B b ∧
    (Q b).cutoff ((Q b).ordinary x) ∈ G.lower a

namespace Words

variable (D : Words G S Q α) {b a r w : ℤ} {q : ℕ} {j : α} {z : E (L b)}

def fields (G : Grading M) (Q : ∀ b, Preliminary I O J (B b)) (b r : ℤ) :=
  B b ⊓ (G.lower r).comap (Q b).cutoff

def page (b : ℤ) (j : α) (q : ℕ) (r w : ℤ) : Submodule ℚ (E (L b)) :=
  (markedIn (fields G Q b (r+w)) (fields G Q b r) q).map
    (Grading.leftMul (D.poly b j))

def accepted (G : Grading M) (k : ℕ) (b w : ℤ) :=
  W (G.lower b) k ⊓ LinearMap.ker (G.cut (b+w))

include S in
lemma fields_closes (hr : 0 ≤ r) : Closes (fields G Q b a) (fields G Q b r) := by
  intro x hx y hy
  refine ⟨?_,?_⟩
  · exact (show Stable (B b) from (S b).ideal) _ _ hy.1
  · have h := (Q b).mixed x hx.1 y
    rw [err,sub_eq_zero] at h
    change (Q b).cutoff ⁅x,y⁆ ∈ G.lower a
    rw [← h]
    exact lower_closes hr _ hx.2 _ hy.2

lemma page_mem {u : E (L b)} (hu : u ∈ markedIn (fields G Q b (r+w)) (fields G Q b r) q) :
    D.poly b j * u ∈ D.page b j q r w :=
  Submodule.mem_map.mpr ⟨_,hu,rfl⟩

lemma supported {u : E (L b)} (hw : 0 ≤ w)
    (hu : u ∈ markedIn (fields G Q b (r+w)) (fields G Q b r) q) : u ∈ W (B b) (q+1) := by
  have e : fields G Q b (r+w) ≤ fields G Q b r :=
    fun _ hx => ⟨hx.1,lower_mono (by omega : r ≤ r+w) hx.2⟩
  exact W_mono inf_le_left (markWithin e hu)

lemma page_bi (hw : 0 ≤ w) (hz : z ∈ D.page b j q r w) :
    z ∈ bi (P b) (B b) (D.deg j) (q+1) := by
  obtain ⟨u,hu,rfl⟩ := hz
  exact Submodule.mul_mem_mul (D.in_P b j) (supported hw hu)

lemma page_vertical (hr : 0 ≤ r) (hw : 0 ≤ w) (hz : z ∈ D.page b j (q+1) r w) :
    (S b).ver z ∈ D.page b j q r w := by
  obtain ⟨u,hu,rfl⟩ := hz
  change (S b).ver (D.poly b j * u) ∈ _
  rw [(S b).ver_mul (D.in_P b j) (supported hw hu),σ_sign (D.in_P b j),smul_mul_assoc]
  exact Submodule.smul_mem _ _
    (D.page_mem (d_markIn (fields_closes (S := S) hr) (fields_closes (S := S) hr) hu))

lemma page_start (hb : 1 ≤ b) {x : E M}
    (hz : x ∈ markedIn (G.lower (r+w)) (G.lower r) q) :
    ExteriorAlgebra.map (Q b).ordinary x ∈ D.page b D.empty q r w := by
  rw [page,D.poly_empty]
  refine Submodule.mem_map.mpr ⟨_,map_markIn (f := (Q b).ordinary)
    (J' := fields G Q b (r+w)) (I' := fields G Q b r)
    (D.ordinary b hb _) (D.ordinary b hb _) hz,?_⟩
  exact one_mul _

lemma page_out (hb : 1 ≤ b) (hr : b ≤ r) (hw : 0 ≤ w)
    (hz : z ∈ D.page b j q r w) :
    ExteriorAlgebra.map (Q b).cutoff z ∈ accepted G (D.deg j+(q+1)) b w := by
  obtain ⟨u,hu,rfl⟩ := hz
  have e := map_markIn (J := fields G Q b (r+w)) (I := fields G Q b r)
    (f := (Q b).cutoff) (J' := G.lower (r+w)) (I' := G.lower r)
    (fun _ hx => hx.2) (fun _ hx => hx.2) hu
  change ExteriorAlgebra.map (Q b).cutoff (D.poly b j * u) ∈ _
  rw [map_mul,accepted,Submodule.mem_inf,LinearMap.mem_ker]
  constructor
  · exact HaefligerThurston.WeightedCE.join_mem (D.positive b hb j)
      (W_mono (lower_mono hr) (markWithin (lower_mono (by omega : r ≤ r+w)) e))
  · rw [cut_mul,marked_killed e (by omega : b+w ≤ r+w),mul_zero]

end Words
end
end HaefligerThurston.WeightedCE
