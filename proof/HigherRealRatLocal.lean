import HigherRealRatFinite
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! Finitely generated subalgebras of a nilpotent rational Lie algebra
are finite-dimensional. Right-nested bracket words suffice by Jacobi. -/

noncomputable section
namespace HaefligerThurston.RationalCE.Local
open Hopf LieModule

variable {L : Type} [LieRing L] [LieAlgebra ℚ L]
  {S : Set L} {x y : L} {n : ℕ}

def words (S : Set L) : ℕ → Set L
  | 0 => S
  | n+1 => Set.image2 (fun x y : L => ⁅x,y⁆) S (words S n)

def span (S : Set L) := Submodule.span ℚ (⋃ n, words S n)

omit [LieAlgebra ℚ L] in
lemma words_finite (h : S.Finite) (n : ℕ) : (words S n).Finite := by
  induction n with
  | zero => exact h
  | succ n ih => exact h.image2 _ ih

lemma words_central (h : x ∈ words S n) : x ∈ lowerCentralSeries ℚ L L n := by
  induction n generalizing x with
  | zero => exact LieSubmodule.mem_top _
  | succ n ih =>
    obtain ⟨a,_,b,hb,rfl⟩ := h
    rw [LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top a) (ih hb)

lemma finite [LieRing.IsNilpotent L] (h : S.Finite) : (⋃ n, words S n).Finite := by
  obtain ⟨k,hk⟩ := (LieModule.isNilpotent_iff ℚ L L).mp
    (inferInstance : LieRing.IsNilpotent L)
  have hf := (Set.finite_Iio k).biUnion (fun i _ => words_finite h i)
  apply (hf.insert 0).subset
  intro z hz
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
  rcases lt_or_ge i k with hlt|hge
  · exact Or.inr (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hlt,hi⟩⟩)
  · have he := antitone_lowerCentralSeries ℚ L L hge (words_central hi)
    rw [hk,LieSubmodule.mem_bot] at he
    exact Or.inl he

lemma gen_lie (hx : x ∈ S) (hy : y ∈ span S) : ⁅x,y⁆ ∈ span S := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    apply Submodule.subset_span
    exact Set.mem_iUnion.mpr ⟨i+1, x,hx,z,hi,rfl⟩
  | zero => rw [lie_zero];exact Submodule.zero_mem _
  | add a b _ _ i j => rw [lie_add];exact Submodule.add_mem _ i j
  | smul c a _ i => rw [lie_smul];exact Submodule.smul_mem _ c i

lemma word_lie (hx : x ∈ words S n) (hy : y ∈ span S) : ⁅x,y⁆ ∈ span S := by
  induction n generalizing x y with
  | zero => exact gen_lie hx hy
  | succ n ih =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hx
    rw [eq_sub_of_add_eq (leibniz_lie a b y).symm]
    exact Submodule.sub_mem _ (gen_lie ha (ih hb hy)) (ih hb (gen_lie ha hy))

lemma span_lie (hx : x ∈ span S) (hy : y ∈ span S) : ⁅x,y⁆ ∈ span S := by
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hz
    exact word_lie hi hy
  | zero => rw [zero_lie];exact Submodule.zero_mem _
  | add a b _ _ i j => rw [add_lie];exact Submodule.add_mem _ i j
  | smul c a _ i => rw [smul_lie];exact Submodule.smul_mem _ c i

def close (S : Set L) : LieSubalgebra ℚ L := ⟨span S, fun hx hy => span_lie hx hy⟩

lemma inside (h : x ∈ S) : x ∈ close S :=
  Submodule.subset_span (s:=⋃ n,words S n) (Set.mem_iUnion.mpr ⟨0,h⟩)

lemma close_finite [LieRing.IsNilpotent L] (h : S.Finite) :
    FiniteDimensional ℚ (close S) :=
  FiniteDimensional.span_of_finite ℚ (finite h)

lemma close_nil (U : LieSubalgebra ℚ L) [LieRing.IsNilpotent L] :
    LieRing.IsNilpotent U :=
  (show Function.Injective U.incl from Subtype.val_injective).lieAlgebra_isNilpotent

lemma close_assoc {ts : Terms} (U : LieSubalgebra ℚ L) (h : AssociativeOn ts L) :
    AssociativeOn ts U := by
  intro x y z
  apply (show Function.Injective U.incl from Subtype.val_injective)
  simp only [law_hom,h _ _ _]

end HaefligerThurston.RationalCE.Local
